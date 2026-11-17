/* Emit the actual isolated stress declarations and rules for the native oracle.
 * No historical proof rule is installed in the emitted source.
 */
const path = require('node:path');
const fs = require('node:fs');
const root = path.resolve(__dirname, '../../../..');
const load = name => require(path.join(root, 'src/v3_2', name));
const k = load('kernel');
const { serializeKernelExpression } = load('lambdapi');
const c3 = load('scale_stress_2b3_representation').compileCoreLfScaleStress2b3Representation();
const stages = [c3.prerequisite.prerequisite, c3.prerequisite, c3];
const base = stages[0].prerequisite;
const modules = [base.initialDeclarations, ...base.compiled.declarations.modules,
    ...stages.flatMap(c => c.compiled.declarations.modules)];
const references = Object.assign({}, ...modules.flatMap(m => [m.externalFreeReferences,
    m.externalTransparentDefinitions, Object.fromEntries(m.linkage.entries.flatMap(l =>
        l.kind === 'free-declaration' && l.backendName ? [[l.coreName, l.backendName]] : []))]));
for (const symbol of Object.values(load('scale_stress_native_pi_support').CORE_STRESS_PI_SUPPORT_SYMBOLS)) {
    const d = c3.compiled.declarations.declaration(symbol);
    if (!d || d.link.kind !== 'free-declaration' || !d.link.backendName) throw new Error(`Missing checked support ${symbol.name}`);
    references[d.link.coreName] = d.link.backendName;
}
const serialize = (term, names = {}) => serializeKernelExpression(term,
    { externalFreeReferences: { ...references, ...names } });
const at = k.provenance('derived', 'native internal-Pi stress conformance');
const lines = ['require open emdash.emdash3_2;'];
const declarations = [
    ...Object.values(load('scale_stress_native_pi_support').CORE_STRESS_PI_SUPPORT_SYMBOLS)
        .map(symbol => c3.compiled.declarations.declaration(symbol)),
    ...stages.flatMap(c => c.compiled.phases.filter(p => p.kind === 'declaration')
        .flatMap(p => p.declarations.declarations))
];
declarations.forEach((d, i) => {
    lines.push(`assert ⊢ @${d.symbol.name} : ${serialize(d.type)};`);
    if (d.body) lines.push(`symbol native_body_${i} : ${serialize(d.type)} ≔ ${serialize(d.body)};`,
        `assert ⊢ @${d.symbol.name} ≡ @native_body_${i};`);
});
let index = 0;
for (const c of stages) for (const p of c.compiled.phases) {
    if (p.kind !== 'runtime') continue;
    const runtime = p.runtime.localProgram;
    for (const rule of runtime.rules) {
        const i = index++, names = Object.fromEntries(rule.variables.map(v => [v.name, `r${i}_${v.name}`]));
        const expression = t => {
            switch (t.tag) {
                case 'universe': return k.kernelUniverse(at);
                case 'bound': return k.kernelBound(t.index, at);
                case 'reference': return k.kernelFree(t.name, at);
                case 'capture': return k.kernelFree(rule.variables[t.slot].name, at);
                case 'application': return k.kernelApplication(t.owner, t.arguments.map(a => ({value:expression(a.value)})), at);
                case 'call': return k.kernelCall(expression(t.callee), t.arguments.map(a => ({plicity:a.plicity,value:expression(a.value)})), at);
                case 'pi': case 'lambda': {
                    const binder = k.kernelBinder(t.binder.hint, expression(t.binder.type), t.binder.mode, at);
                    return t.tag === 'pi' ? k.kernelPi(binder,expression(t.body),at) : k.kernelLambda(binder,expression(t.body),at);
                }
                case 'wildcard': if (t.checking) return expression(t.checking);
            }
            throw new Error(`Unspecified native variable type in ${rule.id}`);
        };
        const lhs = runtime.instantiateRuleLeft(rule, rule.variables.map(v => k.kernelFree(v.name,at)),at);
        const r = runtime.rewriteHead(lhs);
        if (r.status !== 'rewritten' || r.ruleId !== rule.id) throw new Error(`Missing rule ${rule.id}`);
        lines.push(`// ${rule.id}`,
            ...rule.variables.map(v => `symbol ${names[v.name]} : ${serialize(expression(v.type),names)};`),
            `symbol native_rhs_${i} ≔ ${serialize(r.after,names)};`,
            `assert ⊢ ${serialize(lhs,names)} ≡ native_rhs_${i};`);
    }
}
lines.push('symbol K : Cat;', 'symbol E : τ (Catd K);', 'symbol D : τ (Catd K);',
    'assertnot ⊢ @fapp0 (Catd_cat K) Cat_cart (Pi_func K) E ≡ @Pi_cat K D;');
const text = lines.join('\n')+'\n';
const missing = [...new Set(text.match(/\b(?:dttlf_|emdash_v3_2_)\w+/gu) ?? [])];
if (missing.length) throw new Error(`Incomplete native linkage: ${missing.join(', ')}`);
if (process.argv[2] === '-') process.stdout.write(text);
else {
    fs.writeFileSync(process.argv[2], text);
    console.log(`${declarations.length} declarations and ${index} complete runtime comparisons emitted`);
}
