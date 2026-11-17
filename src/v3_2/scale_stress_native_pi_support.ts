/** Native signature closure used only by the isolated internal-Pi stress profile.
 * Existing structural declaration data are reused; no owner or rule is added
 * to the kernel, generic checker, browser, or default transferred profile.
 */
import { binderMode } from './kernel';
import {
    CORE_CATEGORICAL_STRUCTURAL_TRANSFER_MODULE,
    CORE_CATEGORICAL_STRUCTURAL_TRANSFER_LINKAGE
} from './categorical_structural_transfer';
import {
    CORE_DIRECTED_CONTINUATION_TRANSFER_LINKAGE,
    coreDirectedContinuationTransferSymbol
} from './directed_continuation_transfer';
import {
    CoreLfTransferScopedBuilder, coreLfQualifiedSymbol, coreLfTransferAbsentBody,
    createCoreLfModuleSpec, createCoreLfTransferPolicyOverlay
} from './lf_transfer';
import { createCoreLfTransferDeclarationLinkage } from './lf_transfer_compiler';

const moduleId = 'emdash.emdash3_2';
export const CORE_STRESS_PI_SUPPORT_SYMBOLS = Object.freeze({
    ordinary: coreLfQualifiedSymbol(moduleId, 'Functor_cat'),
    cartesian: coreLfQualifiedSymbol(moduleId, 'Functor_cart_cat'),
    inclusion: coreLfQualifiedSymbol(moduleId, 'Functor_cart_include'),
    composition: coreLfQualifiedSymbol(moduleId, 'comp_cat_fapp0'),
    strict: coreLfQualifiedSymbol(moduleId, 'StrictTransfor'),
    strictView: coreLfQualifiedSymbol(moduleId, 'strict_transfor')
});
const category = coreDirectedContinuationTransferSymbol('category-universe');
const decode = coreDirectedContinuationTransferSymbol('decode');
const functor = coreDirectedContinuationTransferSymbol('functor-classifier');
const groupoid = coreDirectedContinuationTransferSymbol('groupoid-universe');
const transfor = coreDirectedContinuationTransferSymbol('transfor-classifier');
const b = new CoreLfTransferScopedBuilder();
const pair = (s: ReturnType<typeof coreLfQualifiedSymbol>, A: ReturnType<typeof b.global>, B: ReturnType<typeof b.global>) =>
    b.call(b.global(s), [A, B].map(value => ({ plicity: 'explicit' as const, value })));
const inclusionType = b.term(b.pi('A', b.global(category), A =>
    b.pi('B', b.global(category), B =>
        b.call(b.global(decode), [{ plicity: 'explicit', value:
            pair(functor, pair(CORE_STRESS_PI_SUPPORT_SYMBOLS.cartesian, A, B),
                pair(CORE_STRESS_PI_SUPPORT_SYMBOLS.ordinary, A, B)) }]),
    binderMode('explicit', 'functorial')), binderMode('explicit', 'functorial')));
const reused = CORE_CATEGORICAL_STRUCTURAL_TRANSFER_MODULE.declarations
    .filter(d => ['Functor_cat', 'Functor_cart_cat', 'comp_cat_fapp0'].includes(d.symbol.name))
    .map((d, order) => ({ ...d, order, body: coreLfTransferAbsentBody() }));
const strictType = (view: boolean) => {
    const b = new CoreLfTransferScopedBuilder();
    const call = (symbol: ReturnType<typeof coreLfQualifiedSymbol>, values: ReturnType<typeof b.global>[], implicit = 0) =>
        b.call(b.global(symbol), values.map((value, i) => ({ value, plicity: i < implicit ? 'implicit' as const : 'explicit' as const })));
    const fn = (A: ReturnType<typeof b.global>, B: ReturnType<typeof b.global>) => call(decode, [call(functor, [A, B])]);
    const implicit = binderMode('implicit', 'functorial'), explicit = binderMode('explicit', 'functorial');
    return b.term(b.pi('A', b.global(category), A => b.pi('B', b.global(category), B =>
        b.pi('F', fn(A, B), F => b.pi('G', fn(A, B), G => view
            ? b.pi('U', call(decode, [call(CORE_STRESS_PI_SUPPORT_SYMBOLS.strict, [A, B, F, G], 2)]),
                _U => call(decode, [call(transfor, [A, B, F, G], 2)]), explicit)
            : b.global(groupoid), view ? implicit : explicit), view ? implicit : explicit), implicit), implicit));
};
export const CORE_STRESS_PI_SUPPORT_MODULE = createCoreLfModuleSpec({
    revision: 'SCALE-STRESS-NATIVE-PI-SIGNATURES-1', moduleId,
    fragmentId: 'native-pi-signature-support', authorityPath: 'emdash2/emdash3_2.lp',
    sourceSha256: 'sha256:9d2e502ecb91ba1f80026644df49810332dfcdab77a22dbd2f6917b5b9019427',
    canonicalExport: { exporterVersion: 'dev-3.0.0-90-gdb4f7809-dirty',
        sha256: 'sha256:ecd5bee18b51f634a77d981ebc6d64ff4e90d3120e1d543e94f469b68d716d58' },
    dependencies: [],
    externalSymbols: [category, decode, functor, groupoid, transfor].map(symbol => ({ symbol, availability: 'earlier-fragment' as const })),
    declarations: [...reused, {
        order: reused.length, symbol: CORE_STRESS_PI_SUPPORT_SYMBOLS.inclusion,
        type: inclusionType, body: coreLfTransferAbsentBody(),
        modifiers: { visibility: 'public', rigidity: 'injective', sourceOpacity: 'opaque' },
        provenance: { authorityPath: 'emdash2/emdash3_2.lp', sourceFragment: 'injective symbol Functor_cart_include (A B : Cat)' }
    }, ...[false, true].map((view, i) => ({
        order: reused.length + 1 + i,
        symbol: view ? CORE_STRESS_PI_SUPPORT_SYMBOLS.strictView : CORE_STRESS_PI_SUPPORT_SYMBOLS.strict,
        type: strictType(view), body: coreLfTransferAbsentBody(),
        modifiers: { visibility: 'public' as const, rigidity: 'injective' as const, sourceOpacity: 'opaque' as const },
        provenance: { authorityPath: 'emdash2/emdash3_2.lp', sourceFragment: view ? 'injective symbol strict_transfor' : 'injective symbol StrictTransfor' }
    }))], inductives: [], runtimeRules: [], proofRules: []
});
export const CORE_STRESS_PI_SUPPORT_POLICY = createCoreLfTransferPolicyOverlay(CORE_STRESS_PI_SUPPORT_MODULE, {
    revision: 'SCALE-STRESS-NATIVE-PI-SIGNATURE-POLICY-1', moduleRevision: CORE_STRESS_PI_SUPPORT_MODULE.revision,
    entries: CORE_STRESS_PI_SUPPORT_MODULE.declarations.map((d, order) => ({
        order, target: { kind: 'declaration' as const, symbol: d.symbol }, policy: 'opaque-signature' as const,
        evidence: 'Existing native signature; structural composition body is withheld in this isolated profile'
    }))
});
export const CORE_STRESS_PI_SUPPORT_LINKAGE = createCoreLfTransferDeclarationLinkage(CORE_STRESS_PI_SUPPORT_MODULE, {
    revision: 'SCALE-STRESS-NATIVE-PI-LINKAGE-1', moduleRevision: CORE_STRESS_PI_SUPPORT_MODULE.revision,
    entries: [
        ...CORE_STRESS_PI_SUPPORT_MODULE.externalSymbols.map((e, order) => {
            const link = CORE_DIRECTED_CONTINUATION_TRANSFER_LINKAGE.entries.find(l => l.symbol.name === e.symbol.name);
            if (!link) throw new Error(`Missing Pi support dependency ${e.symbol.name}`);
            return { ...link, order };
        }),
        ...CORE_STRESS_PI_SUPPORT_MODULE.declarations.map((d, index) => {
            const link = CORE_CATEGORICAL_STRUCTURAL_TRANSFER_LINKAGE.entries.find(l => l.symbol.name === d.symbol.name);
            const order = CORE_STRESS_PI_SUPPORT_MODULE.externalSymbols.length + index;
            return link ? { ...link, order } : {
                order, symbol: d.symbol, kind: 'free-declaration' as const,
                coreName: `emdash_v3_2_scale_stress_pi_${d.symbol.name}`, backendName: d.symbol.name
            };
        })
    ]
});
