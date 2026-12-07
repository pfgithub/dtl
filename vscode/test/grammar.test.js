const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const test = require('node:test');
const onig = require('vscode-oniguruma');
const textmate = require('vscode-textmate');

async function grammar() {
    const wasm = fs.readFileSync(require.resolve('vscode-oniguruma/release/onig.wasm'));
    await onig.loadWASM(wasm);
    const file = path.join(__dirname, '../syntaxes/dtl.tmLanguage.json');
    const registry = new textmate.Registry({
        onigLib: Promise.resolve({
            createOnigScanner: patterns => new onig.OnigScanner(patterns),
            createOnigString: text => new onig.OnigString(text),
        }),
        loadGrammar: async () => textmate.parseRawGrammar(fs.readFileSync(file, 'utf8'), file),
    });
    return registry.loadGrammar('source.dtl');
}

function tokenAt(line, tokens, word) {
    const index = line.indexOf(word);
    assert.ok(index >= 0, word);
    return tokens.find(t => t.startIndex <= index && index < t.endIndex).scopes;
}

test('DTL grammar highlights nested angles, Unicode comments and dependent forms', async () => {
    const g = await grammar();
    const source = [
        'identity = <A: Sort<max(0, u)>, P: (a: A) => Prop> => (a: A, p: P(a)) => p;',
        'wrapped = Outer<Inner<Flag>, x => Inner<Flag>>(x);',
        'match (f,g) motive (x => Type) {',
        '    .node((p: P,q)) with (ih) => ih, // 🐚',
        '    respect (a,b,h) => .refl,',
        '};',
        'open = Exists<A,',
        '    predicate => predicate;',
        'after: Type = 12;',
        'block = { value = after; -> value }',
    ];
    let state = textmate.INITIAL;
    const results = source.map(line => {
        const result = g.tokenizeLine(line, state);
        state = result.ruleStack;
        return result.tokens;
    });
    const has = (line, word, scope) => assert.ok(
        tokenAt(source[line], results[line], word).includes(scope), `${word} needs ${scope}`
    );
    has(0, 'identity', 'entity.name.function.dtl');
    has(0, 'Sort', 'storage.type.dtl');
    has(0, '0', 'constant.numeric.integer.dtl');
    has(0, 'max', 'support.function.universe.dtl');
    has(1, '=>', 'keyword.operator.function.dtl');
    has(1, 'Flag>>', 'meta.implicit.dtl');
    has(2, 'motive', 'keyword.control.dtl');
    has(3, 'node', 'entity.name.tag.constructor.dtl');
    has(3, 'p:', 'variable.parameter.dtl');
    has(3, 'with', 'keyword.control.dtl');
    has(3, '🐚', 'comment.line.double-slash.dtl');
    has(4, 'respect', 'keyword.control.dtl');
    has(4, 'refl', 'entity.name.tag.constructor.dtl');
    has(8, 'after', 'entity.name.function.dtl');
    has(8, '12', 'invalid.illegal.number.dtl');
    has(9, '->', 'keyword.control.return.dtl');
    assert.ok(!tokenAt(source[8], results[8], 'after').includes('meta.implicit.dtl'));
});
