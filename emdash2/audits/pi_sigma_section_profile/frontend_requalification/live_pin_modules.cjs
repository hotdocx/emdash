/* Existing live-pin scopes only; not new transfer or qualification. */
const path = require('node:path');
const crypto = require('node:crypto');
const root = path.resolve(__dirname, '../../../..');
const names = process.argv.length > 2 ? process.argv.slice(2) : [
    'categorical_fibred_product_transfer', 'categorical_fibred_structure_transfer',
    'categorical_displayed_evaluation_transfer', 'categorical_displayed_chain_2a_closure_transfer',
    'categorical_displayed_nd_higher_foundation_transfer', 'categorical_displayed_nd_higher_target_transfer',
    'categorical_hom_catd_action_transfer', 'categorical_homd_duality_transfer',
    'categorical_mixed_mode_transfer', 'categorical_direct_mixed_constant_middle_transfer',
    // These existing scopes share a pin with the live assertions above.
    'categorical_compositional_natural_transfer', 'categorical_mixed_action_transfer',
    'categorical_direct_mixed_source_action_transfer', 'categorical_direct_mixed_weakening_transfer',
    'categorical_direct_mixed_product_distribution_transfer', 'categorical_direct_mixed_introduction_transfer'
];
const digest = value => crypto.createHash('sha256').update(JSON.stringify(value)).digest('hex');
const modules = [];
for (const file of names) {
    const exported = require(path.join(root, 'src/v3_2', file));
    for (const [name, value] of Object.entries(exported)) {
        if (!value || !Array.isArray(value.declarations) || !Array.isArray(value.runtimeRules) || !Array.isArray(value.proofRules)) continue;
        modules.push({
            file, name, revision: value.revision, sourceSha256: value.sourceSha256,
            moduleSha256: digest(value),
            declarations: value.declarations.map(d => ({name: d.symbol.name,
                modifiers: d.modifiers, bodyKind: d.body.kind, typeSha256: digest(d.type),
                bodySha256: digest(d.body), sourceFragment: d.provenance.sourceFragment})),
            runtimeRules: value.runtimeRules.map(r => ({id: r.id, owner: r.sourceOwner.name,
                ruleSha256: digest(r), sourceFragment: r.provenance.sourceFragment})),
            proofRules: value.proofRules.map(r => ({id: r.id, ruleSha256: digest(r),
                sourceFragment: r.provenance.sourceFragment}))
        });
    }
}
process.stdout.write(JSON.stringify({status: 'existing live-pin selection inventory only', modules}, null, 2) + '\n');
