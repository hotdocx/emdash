/* Inventory current selected transfer data; this does not qualify a profile. */
const path = require('node:path');
const crypto = require('node:crypto');
const root = path.resolve(__dirname, '../../../..');
const load = name => require(path.join(root, 'src/v3_2', name));
const binder = load('categorical_fibred_binder_transfer');
const transfd = load('categorical_fibred_transfd_transfer');
const chain = load('categorical_displayed_chain_transfer');
const pathind = load('pathind_fixed_source_transfer');
const modules = [
    ['binder-forward', binder.compileCoreCategoricalFibredBinderTransfer().mixed.plan.sourceModule],
    ['binder-runtime', binder.CORE_CATEGORICAL_FIBRED_BINDER_RUNTIME_MODULE],
    ...Object.entries(transfd).filter(([name]) => /^CORE_CATEGORICAL_FIBRED_TRANSFD_(?:TRANSFER|RUNTIME|PROOF)_MODULE$/.test(name)),
    ...Object.entries(chain).filter(([name]) => /^CORE_CATEGORICAL_DISPLAYED_CHAIN_(?:PREREQUISITE|PREREQUISITE_RUNTIME|TRANSFER|RUNTIME)_MODULE$/.test(name)),
    ...Object.entries(pathind).filter(([name]) => /^CORE_PATHIND_FIXED_SOURCE_1C_(?:TRUSTED|RUNTIME|LIBRARY)_MODULE$/.test(name))
];
const digest = value => crypto.createHash('sha256').update(JSON.stringify(value)).digest('hex');
const result = modules.map(([name, module]) => ({
    name, revision: module.revision, sourceSha256: module.sourceSha256,
    moduleSha256: digest(module),
    declarations: module.declarations.map(d => ({
        name: d.symbol.name, modifiers: d.modifiers, bodyKind: d.body.kind,
        typeSha256: digest(d.type), bodySha256: digest(d.body),
        sourceFragment: d.provenance.sourceFragment
    })),
    runtimeRules: module.runtimeRules.map(r => ({
        id: r.id, owner: r.sourceOwner.name, sourceFragment: r.provenance.sourceFragment
    })),
    proofRules: module.proofRules.map(r => ({
        id: r.id, sourceFragment: r.provenance.sourceFragment
    }))
}));
process.stdout.write(JSON.stringify({status: 'selection inventory only', modules: result}, null, 2) + '\n');
