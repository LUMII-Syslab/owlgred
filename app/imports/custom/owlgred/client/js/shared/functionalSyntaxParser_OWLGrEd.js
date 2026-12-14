export const functionalSyntaxPrefixes = Object.freeze({
  owl: 'http://www.w3.org/2002/07/owl#',
  rdf: 'http://www.w3.org/1999/02/22-rdf-syntax-ns#',
  rdfs: 'http://www.w3.org/2000/01/rdf-schema#',
  xsd: 'http://www.w3.org/2001/XMLSchema#'
});

const prefixInitial = String.raw`A-Za-z\u00C0-\u00D6\u00D8-\u00F6\u00F8-\u02FF\u0370-\u037D\u037F-\u1FFF\u200C-\u200D\u2070-\u218F\u2C00-\u2FEF\u3001-\uD7FF\uF900-\uFDCF\uFDF0-\uFFFD\u{10000}-\u{EFFFF}`;
const nameCharacter = prefixInitial + String.raw`_0-9\u00B7\u0300-\u036F\u203F-\u2040-`;
const prefixName = new RegExp('^[' + prefixInitial + '](?:[.' + nameCharacter + ']*[' + nameCharacter + '])?$', 'u');
const localName = new RegExp('^[' + prefixInitial + '_0-9](?:[.' + nameCharacter + ']*[' + nameCharacter + '])?$', 'u');
export function isAnonymousIndividual(value) {
  return typeof value === 'string' && value.startsWith('_:') && localName.test(value.slice(2));
}

const absoluteIri = /^[A-Za-z][A-Za-z0-9+.-]*:/;
const iriForbidden = /[\u0000-\u0020\u007f<>"{}|^\x60\\]/u;
const keyword = /^[A-Za-z][A-Za-z0-9]*$/;
const languageTag = /[A-Za-z]+(?:-[A-Za-z0-9]+)*/y;

function trivia() {
  return /(?:[\s\uFEFF]+|#[^\r\n]*)*/y;
}

export function looksLikeFunctionalSyntax(source) {
  const space = trivia();
  space.exec(source);
  const header = /(?:Prefix|Ontology)/y;
  header.lastIndex = space.lastIndex;
  if (!header.exec(source)) return false;
  space.lastIndex = header.lastIndex;
  space.exec(source);
  return source[space.lastIndex] === '(';
}

function inputError(source, message, offset) {
  const lines = source.slice(0, offset).split(/\r\n|\n|\r/);
  const column = Array.from(lines.at(-1)).length + 1;
  return new SyntaxError('OWL Functional Syntax, line ' + lines.length + ', column ' + column + '. ' + message);
}

function lexer(source, fail) {
  const space = trivia();
  const word = /[^\s()<>"=@^#]+/uy;
  let offset = 0;

  return function next() {
    space.lastIndex = offset;
    space.exec(source);
    const start = space.lastIndex;
    offset = start;
    if (offset === source.length) return null;
    const char = source[offset++];

    if (char === '(' || char === ')' || char === '=') return {kind: char, offset: start};
    if (char === '^' && source[offset] === '^') {
      offset++;
      return {kind: '^^', offset: start};
    }
    if (char === '<') {
      const end = source.indexOf('>', offset);
      if (end < 0) fail('Unterminated IRI.', start);
      const value = source.slice(offset, end);
      if (!absoluteIri.test(value) || iriForbidden.test(value)) fail('Expected an absolute IRI.', start);
      offset = end + 1;
      return {kind: 'iri', value, offset: start};
    }
    if (char === '"') {
      let value = '';
      let run = offset;
      while (offset < source.length) {
        const current = source[offset++];
        if (current === '"') return {kind: 'literal', value: value + source.slice(run, offset - 1), offset: start};
        if (current !== '\\') continue;
        const escape = source[offset++];
        if (escape !== '\\' && escape !== '"') fail('A string escape must be a backslash or a double quote.', offset - 2);
        value += source.slice(run, offset - 2) + escape;
        run = offset;
      }
      fail('Unterminated string.', start);
    }
    if (char === '@') {
      languageTag.lastIndex = offset;
      const match = languageTag.exec(source);
      if (!match) fail('Expected a language tag.', start);
      offset = languageTag.lastIndex;
      return {kind: 'language', value: match[0], offset: start};
    }
    word.lastIndex = start;
    const match = word.exec(source);
    if (!match) fail('Unexpected character ' + char + '.', start);
    offset = word.lastIndex;
    return {kind: 'word', value: match[0], offset: start};
  };
}

export function parseFunctionalSyntax(source) {
  const prefixes = new Map(Object.entries(functionalSyntaxPrefixes));
  const fail = (message, offset) => { throw inputError(source, message, offset); };
  const next = lexer(source, fail);
  let token = next();

  function advance() {
    const current = token;
    token = next();
    return current;
  }

  function expect(kind, value) {
    if (token?.kind !== kind || (value !== undefined && token.value !== value)) {
      fail('Expected ' + (value ?? kind) + '.', token?.offset ?? source.length);
    }
    return advance();
  }

  function readIri(current) {
    if (current.kind === 'iri') return current;
    const separator = current.value.indexOf(':');
    const prefix = current.value.slice(0, separator);
    const local = current.value.slice(separator + 1);
    if (separator < 0 || (prefix && !prefixName.test(prefix)) || (local && !localName.test(local))) {
      fail('Invalid abbreviated IRI ' + current.value + '.', current.offset);
    }
    if (!prefixes.has(prefix)) fail('Undeclared prefix ' + prefix + ':.', current.offset);
    return {kind: 'iri', value: prefixes.get(prefix) + local, offset: current.offset};
  }

  function readTerm(depth = 0) {
    if (!token) fail('Unexpected end of the ontology.', source.length);
    if (depth > 256) fail('The ontology exceeds the supported nesting depth.', token.offset);
    const current = advance();
    if (current.kind === '(' || (current.kind === 'word' && keyword.test(current.value) && token?.kind === '(')) {
      const name = current.kind === '(' ? null : current.value;
      if (name) advance();
      const args = [];
      while (token?.kind !== ')') args.push(readTerm(depth + 1));
      const closing = advance();
      return {kind: name ? 'call' : 'group', name, args, offset: current.offset, end: closing.offset + 1};
    }
    if (current.kind === 'literal') {
      if (token?.kind === 'language') current.language = advance().value;
      else if (token?.kind === '^^') {
        advance();
        if (token?.kind !== 'iri' && token?.kind !== 'word') fail('Expected a datatype IRI.', token?.offset ?? source.length);
        current.datatype = readIri(advance()).value;
      }
      return current;
    }
    if (current.kind === 'iri') return current;
    if (current.kind === 'word') {
      if (/^\d+$/.test(current.value)) return {...current, kind: 'cardinality'};
      if (isAnonymousIndividual(current.value)) return {...current, kind: 'anonymous'};
      if (current.value.includes(':')) return readIri(current);
    }
    fail('Expected an IRI, literal, cardinality or OWL construct.', current.offset);
  }

  const declared = new Set();
  while (token?.kind === 'word' && token.value === 'Prefix') {
    advance();
    expect('(');
    const label = expect('word');
    const prefix = label.value.slice(0, -1);
    if (!label.value.endsWith(':') || (prefix && !prefixName.test(prefix))) fail('Invalid prefix name.', label.offset);
    expect('=');
    const namespace = expect('iri').value;
    expect(')');
    if (declared.has(prefix) && prefixes.get(prefix) !== namespace) {
      fail('Conflicting declarations for prefix ' + label.value + '.', label.offset);
    }
    declared.add(prefix);
    prefixes.set(prefix, namespace);
  }

  expect('word', 'Ontology');
  expect('(');
  const isHeaderIri = () => token?.kind === 'iri' ||
    (token?.kind === 'word' && token.value.includes(':') && !token.value.startsWith('_:'));
  const ontologyIri = isHeaderIri() ? readIri(advance()).value : null;
  const versionIri = isHeaderIri() ? readIri(advance()).value : null;
  const imports = [];
  const annotations = [];
  const axioms = [];

  while (token?.kind !== ')') {
    const statement = readTerm();
    if (statement.kind !== 'call') fail('Expected an ontology import, annotation or axiom.', statement.offset);
    if (statement.name === 'Import') {
      if (annotations.length || axioms.length) fail('An Import must precede ontology annotations and axioms.', statement.offset);
      if (statement.args.length !== 1 || statement.args[0].kind !== 'iri') {
        fail('An Import requires one IRI.', statement.offset);
      }
      imports.push(statement.args[0].value);
    } else if (statement.name === 'Annotation') {
      if (axioms.length) fail('An ontology annotation must precede axioms.', statement.offset);
      annotations.push(statement);
    } else axioms.push(statement);
  }
  advance();
  if (token) fail('Unexpected content after the Ontology block.', token.offset);
  return {prefixes: Object.fromEntries(prefixes), ontologyIri, versionIri, imports, annotations, axioms};
}

export function functionalSyntaxError(source, node, message) {
  return inputError(source, message, node?.offset ?? source.length);
}
