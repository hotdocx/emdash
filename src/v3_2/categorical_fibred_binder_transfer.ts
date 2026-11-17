/**
 * FIBRED-BINDER-1 transfer closure for direct displayed-functor abstraction.
 *
 * The Catd/Sigma-projection declarations are reused on top of
 * FIBRED-STRUCTURE-1A. The historical SCALE-STRESS-2A category comparison is
 * not installed: displayed maps enter the broader Sigma section category
 * through its explicit forward constructor.
 */

import {
    CORE_CATEGORICAL_FIBRED_BINDER_CONTRACT,
    validateCoreCategoricalFibredBinderContract
} from './categorical_fibred_binder_contract';
import {
    CoreCategoricalFibredStructureCompilation,
    compileCoreCategoricalFibredStructureTransfer
} from './categorical_fibred_structure_transfer';
import {
    CORE_CATEGORICAL_DEPENDENT_COMPOSITION_SYMBOLS
} from './categorical_dependent_composition_transfer';
import {
    CORE_DIRECTED_1A_PRIMITIVE_NAMES
} from './directed_1a';
import {
    CORE_DIRECTED_CONTINUATION_TRANSFER_LINKAGE,
    coreDirectedContinuationTransferSymbol
} from './directed_continuation_transfer';
import {
    KernelExpression,
    Provenance,
    binderMode,
    kernelApplication,
    kernelCall,
    kernelFree
} from './kernel';
import {
    CoreLfDeclarationEnvironment
} from './lf_declarations';
import {
    CoreLfModuleSpec,
    CoreLfTransferBuilderExpression,
    CoreLfTransferPolicyOverlay,
    CoreLfTransferRuntimeRule,
    CoreLfTransferScopedBuilder,
    coreLfQualifiedSymbol,
    coreLfTransferAbsentBody,
    createCoreLfModuleSpec,
    createCoreLfTransferPolicyOverlay
} from './lf_transfer';
import {
    CoreLfCompiledDeclarationModule
} from './lf_transfer_compiler';
import {
    CoreLfCompiledMixedModule,
    CoreLfMixedProofPhase,
    compileCoreLfMixedPhases,
    createCoreLfMixedDeclarationLinkage,
    planCoreLfMixedPhases
} from './lf_transfer_mixed';
import {
    CoreLfCompiledProofProgram,
    CoreLfComposedProofProgram,
    compileCoreLfProofProgram
} from './lf_transfer_proof';
import {
    CoreLfCompiledRuntimeFragment,
    CoreLfCompiledRuntimeProgram,
    CoreLfComposedRuntimeProgram,
    compileCoreLfRuntimeFragment
} from './lf_transfer_runtime';
import {
    CORE_LF_SCALE_STRESS_2A_LINKAGE,
    CORE_LF_SCALE_STRESS_2A_MODULE,
    CORE_LF_SCALE_STRESS_2A_POLICY,
    CORE_LF_SCALE_STRESS_2A_PLAN
} from './scale_stress_2_representation';

export const CORE_CATEGORICAL_FIBRED_BINDER_TRANSFER_REVISION =
    'FIBRED-BINDER-1-EXPLICIT-SIGMA-SECTION-2' as const;

// Qualified selected commands; ancestor profiles keep their independent pins.
export const CORE_CATEGORICAL_FIBRED_BINDER_SOURCE_SHA256 =
    'sha256:9d2e502ecb91ba1f80026644df49810332dfcdab77a22dbd2f6917b5b9019427';

const MODULE_ID = 'emdash.emdash3_2';

const category =
    coreDirectedContinuationTransferSymbol('category-universe');
const decodeOwner =
    coreDirectedContinuationTransferSymbol('decode');
const objectClassifier =
    coreDirectedContinuationTransferSymbol('object-classifier');
const functorClassifier =
    coreDirectedContinuationTransferSymbol('functor-classifier');
const categoryOfCategories =
    coreDirectedContinuationTransferSymbol(
        'category-of-categories'
    );
const familyCoefficient =
    coreDirectedContinuationTransferSymbol('cartesian-category-coefficient');
const displayedCategoryCategory =
    coreDirectedContinuationTransferSymbol(
        'displayed-category-category'
    );
const displayedFunctorCategory =
    coreDirectedContinuationTransferSymbol(
        'displayed-functor-category'
    );
const functorObject =
    coreDirectedContinuationTransferSymbol('functor-object');
const transforComponentCapped =
    coreDirectedContinuationTransferSymbol(
        'transfor-component-capped'
    );
const {
    genericComposition
} = CORE_CATEGORICAL_DEPENDENT_COMPOSITION_SYMBOLS;

interface BuilderArgument {
    readonly plicity: 'explicit' | 'implicit';
    readonly value: CoreLfTransferBuilderExpression;
}

const call = (
    builder: CoreLfTransferScopedBuilder,
    callee: CoreLfTransferBuilderExpression,
    arguments_: readonly BuilderArgument[]
): CoreLfTransferBuilderExpression =>
    builder.call(callee, arguments_);

const globalCall = (
    builder: CoreLfTransferScopedBuilder,
    symbol: Parameters<CoreLfTransferScopedBuilder['global']>[0],
    arguments_: readonly BuilderArgument[]
): CoreLfTransferBuilderExpression =>
    call(builder, builder.global(symbol), arguments_);

const decode = (
    builder: CoreLfTransferScopedBuilder,
    classifier: CoreLfTransferBuilderExpression
): CoreLfTransferBuilderExpression =>
    globalCall(builder, decodeOwner, [{
        plicity: 'explicit',
        value: classifier
    }]);

const objectType = (
    builder: CoreLfTransferScopedBuilder,
    base: CoreLfTransferBuilderExpression
): CoreLfTransferBuilderExpression =>
    decode(builder, globalCall(builder, objectClassifier, [{
        plicity: 'explicit',
        value: base
    }]));

const functorType = (
    builder: CoreLfTransferScopedBuilder,
    source: CoreLfTransferBuilderExpression,
    target: CoreLfTransferBuilderExpression
): CoreLfTransferBuilderExpression =>
    decode(builder, globalCall(builder, functorClassifier, [
        { plicity: 'explicit', value: source },
        { plicity: 'explicit', value: target }
    ]));

const displayedCategoryAt = (
    builder: CoreLfTransferScopedBuilder,
    base: CoreLfTransferBuilderExpression
): CoreLfTransferBuilderExpression =>
    globalCall(builder, displayedCategoryCategory, [
        { plicity: 'explicit', value: base }
    ]);

const displayedFamilyType = (
    builder: CoreLfTransferScopedBuilder,
    base: CoreLfTransferBuilderExpression
): CoreLfTransferBuilderExpression =>
    objectType(builder, displayedCategoryAt(builder, base));

const displayedFunctorType = (
    builder: CoreLfTransferScopedBuilder,
    base: CoreLfTransferBuilderExpression,
    sourceFamily: CoreLfTransferBuilderExpression,
    targetFamily: CoreLfTransferBuilderExpression
): CoreLfTransferBuilderExpression =>
    objectType(
        builder,
        globalCall(builder, displayedFunctorCategory, [
            { plicity: 'implicit', value: base },
            { plicity: 'explicit', value: sourceFamily },
            { plicity: 'explicit', value: targetFamily }
        ])
    );

const fapp0At = (
    builder: CoreLfTransferScopedBuilder,
    source: CoreLfTransferBuilderExpression,
    target: CoreLfTransferBuilderExpression,
    functor: CoreLfTransferBuilderExpression,
    object: CoreLfTransferBuilderExpression
): CoreLfTransferBuilderExpression =>
    globalCall(builder, functorObject, [
        { plicity: 'implicit', value: source },
        { plicity: 'implicit', value: target },
        { plicity: 'explicit', value: functor },
        { plicity: 'explicit', value: object }
    ]);

const tapp0At = (
    builder: CoreLfTransferScopedBuilder,
    source: CoreLfTransferBuilderExpression,
    target: CoreLfTransferBuilderExpression,
    sourceFunctor: CoreLfTransferBuilderExpression,
    targetFunctor: CoreLfTransferBuilderExpression,
    object: CoreLfTransferBuilderExpression,
    transfor: CoreLfTransferBuilderExpression
): CoreLfTransferBuilderExpression =>
    globalCall(builder, transforComponentCapped, [
        { plicity: 'implicit', value: source },
        { plicity: 'implicit', value: target },
        { plicity: 'implicit', value: sourceFunctor },
        { plicity: 'implicit', value: targetFunctor },
        { plicity: 'explicit', value: object },
        { plicity: 'explicit', value: transfor }
    ]);

const composeAt = (
    builder: CoreLfTransferScopedBuilder,
    base: CoreLfTransferBuilderExpression,
    source: CoreLfTransferBuilderExpression,
    middle: CoreLfTransferBuilderExpression,
    target: CoreLfTransferBuilderExpression,
    outer: CoreLfTransferBuilderExpression,
    inner: CoreLfTransferBuilderExpression
): CoreLfTransferBuilderExpression =>
    globalCall(builder, genericComposition, [
        { plicity: 'implicit', value: base },
        { plicity: 'implicit', value: source },
        { plicity: 'implicit', value: middle },
        { plicity: 'implicit', value: target },
        { plicity: 'explicit', value: outer },
        { plicity: 'explicit', value: inner }
    ]);

const componentCompositionRule =
(): CoreLfTransferRuntimeRule => {
    const builder = new CoreLfTransferScopedBuilder();
    const K = builder.capture('K');
    const E = builder.capture('E');
    const D = builder.capture('D');
    const C = builder.capture('C');
    const x = builder.capture('x');
    const FF = builder.capture('FF');
    const GG = builder.capture('GG');
    const cat = builder.global(familyCoefficient);
    const catd = displayedCategoryAt(builder, K);
    const Ex = fapp0At(builder, K, cat, E, x);
    const Dx = fapp0At(builder, K, cat, D, x);
    const Cx = fapp0At(builder, K, cat, C, x);
    return {
        order: 0,
        id: 'categorical.displayed-functor-composition.point',
        groupId: 'categorical.displayed-functor-composition',
        clauseOrder: 0,
        sourceOwner: transforComponentCapped,
        variables: [
            {
                name: 'K',
                type: builder.template(builder.global(category))
            },
            {
                name: 'E',
                type: builder.template(displayedFamilyType(builder, K))
            },
            {
                name: 'D',
                type: builder.template(displayedFamilyType(builder, K))
            },
            {
                name: 'C',
                type: builder.template(displayedFamilyType(builder, K))
            },
            {
                name: 'x',
                type: builder.template(objectType(builder, K))
            },
            {
                name: 'FF',
                type: builder.template(
                    displayedFunctorType(builder, K, D, C)
                )
            },
            {
                name: 'GG',
                type: builder.template(
                    displayedFunctorType(builder, K, E, D)
                )
            }
        ],
        left: builder.pattern(tapp0At(
            builder,
            K,
            cat,
            E,
            C,
            x,
            composeAt(
                builder,
                catd,
                E,
                D,
                C,
                FF,
                GG
            )
        )),
        right: builder.template(composeAt(
            builder,
            cat,
            Ex,
            Dx,
            Cx,
            tapp0At(builder, K, cat, D, C, x, FF),
            tapp0At(builder, K, cat, E, D, x, GG)
        )),
        provenance: {
            authorityPath: 'emdash2/emdash3_2.lp',
            sourceFragment:
                'rule @tapp0_fapp0 $K Cat_cart $E $C $x ' +
                '(@comp_fapp0 (@Catd_cat $K) $E $D $C $FF $GG)'
        }
    };
};

const coefficientCompositionRule = (): CoreLfTransferRuntimeRule => {
    const b = new CoreLfTransferScopedBuilder();
    const A = b.capture('A'), B = b.capture('B'), C = b.capture('C');
    const F = b.capture('F'), G = b.capture('G');
    return {
        order: 2,
        id: 'categorical.family-coefficient.composition',
        groupId: 'categorical.family-coefficient-composition',
        clauseOrder: 0,
        sourceOwner: genericComposition,
        variables: [
            ...['A', 'B', 'C'].map(name => ({ name, type: b.template(b.global(category)) })),
            { name: 'F', type: b.template(functorType(b, B, C)) },
            { name: 'G', type: b.template(functorType(b, A, B)) }
        ],
        left: b.pattern(composeAt(b, b.global(familyCoefficient), A, B, C, F, G)),
        right: b.template(composeAt(b, b.global(categoryOfCategories), A, B, C, F, G)),
        provenance: {
            authorityPath: 'emdash2/emdash3_2.lp',
            sourceFragment: 'rule @comp_fapp0 Cat_cart $A $B $C $G $F'
        }
    };
};

const binderRuntimeRules = Object.freeze([
    componentCompositionRule(),
    coefficientCompositionRule()
].map((rule, order) => ({ ...rule, order })));

export const CORE_CATEGORICAL_FIBRED_BINDER_RUNTIME_MODULE:
CoreLfModuleSpec = createCoreLfModuleSpec({
    revision:
        'FIBRED-BINDER-1-EXISTING-POINTWISE-COMPOSITION-RUNTIME-1',
    moduleId: MODULE_ID,
    fragmentId: 'fibred-binder-1-pointwise-composition-runtime',
    authorityPath: 'emdash2/emdash3_2.lp',
    sourceSha256:
        CORE_CATEGORICAL_FIBRED_BINDER_SOURCE_SHA256,
    dependencies: [],
    externalSymbols: [
        category,
        decodeOwner,
        objectClassifier,
        functorClassifier,
        categoryOfCategories,
        familyCoefficient,
        displayedCategoryCategory,
        displayedFunctorCategory,
        functorObject,
        transforComponentCapped,
        genericComposition
    ].map(symbol => ({
        symbol,
        availability: 'earlier-fragment' as const
    })),
    declarations: [],
    inductives: [],
    runtimeRules: binderRuntimeRules,
    proofRules: []
});

export const CORE_CATEGORICAL_FIBRED_BINDER_RUNTIME_POLICY:
CoreLfTransferPolicyOverlay = createCoreLfTransferPolicyOverlay(
    CORE_CATEGORICAL_FIBRED_BINDER_RUNTIME_MODULE,
    {
        revision:
            'FIBRED-BINDER-1-EXISTING-POINTWISE-' +
            'COMPOSITION-RUNTIME-POLICY-1',
        moduleRevision:
            CORE_CATEGORICAL_FIBRED_BINDER_RUNTIME_MODULE.revision,
        entries: binderRuntimeRules.map((rule, order) => ({
            order,
            target: {
                kind: 'runtime-rule' as const,
                id: rule.id
            },
            policy: 'runtime-rewrite' as const,
            evidence:
                'Exact active pointwise composition computation required ' +
                'by the displayed composition consumer'
        }))
    }
);

const sigmaProjectionPullback =
    CORE_LF_SCALE_STRESS_2A_MODULE.declarations[1].symbol;
const sigmaCategory = coreDirectedContinuationTransferSymbol('sigma-category');
const sectionCategory = coreDirectedContinuationTransferSymbol('section-category');
const sigmaSection = coreLfQualifiedSymbol(MODULE_ID, 'sigma_functord_sec');
const sigmaSectionFunctor = coreLfQualifiedSymbol(MODULE_ID, 'sigma_functord_sec_func');
const implicitMode = binderMode('implicit', 'functorial');
const explicitMode = binderMode('explicit', 'functorial');

const forwardClassifiers = (
    b: CoreLfTransferScopedBuilder,
    K: CoreLfTransferBuilderExpression,
    R: CoreLfTransferBuilderExpression,
    D: CoreLfTransferBuilderExpression
) => ({
    direct: globalCall(b, displayedFunctorCategory, [
        { plicity: 'implicit', value: K },
        { plicity: 'explicit', value: R },
        { plicity: 'explicit', value: D }
    ]),
    section: globalCall(b, sectionCategory, [
        { plicity: 'implicit', value: globalCall(b, sigmaCategory, [
            { plicity: 'implicit', value: K },
            { plicity: 'explicit', value: R }
        ]) },
        { plicity: 'explicit', value: globalCall(b, sigmaProjectionPullback, [
            { plicity: 'implicit', value: K },
            { plicity: 'explicit', value: R },
            { plicity: 'explicit', value: D }
        ]) }
    ])
});

const forwardType = (whole: boolean) => {
    const b = new CoreLfTransferScopedBuilder();
    return b.term(b.pi('K', b.global(category), K =>
        b.pi('R', displayedFamilyType(b, K), R =>
            b.pi('D', displayedFamilyType(b, K), D => {
                const { direct, section } = forwardClassifiers(b, K, R, D);
                return whole ? functorType(b, direct, section)
                    : b.pi('FF', objectType(b, direct),
                        () => objectType(b, section), explicitMode);
            }, implicitMode), implicitMode), implicitMode));
};

const forwardApply = (
    b: CoreLfTransferScopedBuilder,
    K: CoreLfTransferBuilderExpression,
    R: CoreLfTransferBuilderExpression,
    D: CoreLfTransferBuilderExpression,
    FF?: CoreLfTransferBuilderExpression
) => globalCall(b, FF === undefined ? sigmaSectionFunctor : sigmaSection, [
    { plicity: 'implicit', value: K },
    { plicity: 'implicit', value: R },
    { plicity: 'implicit', value: D },
    ...(FF === undefined ? [] : [{ plicity: 'explicit' as const, value: FF }])
]);

const forwardObjectRule = (): CoreLfTransferRuntimeRule => {
    const b = new CoreLfTransferScopedBuilder();
    const K = b.capture('K'), R = b.capture('R'), D = b.capture('D'), FF = b.capture('FF');
    const { direct, section } = forwardClassifiers(b, K, R, D);
    return {
        order: 4,
        id: 'categorical.sigma-section.forward-object',
        groupId: 'categorical.sigma-section.forward-object',
        clauseOrder: 0,
        sourceOwner: functorObject,
        variables: [
            { name: 'K', type: b.template(b.global(category)) },
            { name: 'R', type: b.template(displayedFamilyType(b, K)) },
            { name: 'D', type: b.template(displayedFamilyType(b, K)) },
            { name: 'FF', type: b.template(objectType(b, direct)) }
        ],
        left: b.pattern(fapp0At(b, b.wildcard(direct), b.wildcard(section),
            forwardApply(b, K, R, D), FF)),
        right: b.template(forwardApply(b, K, R, D, FF)),
        provenance: {
            authorityPath: 'emdash2/emdash3_2.lp',
            sourceFragment: 'rule @fapp0 _ _ (@sigma_functord_sec_func $K $R $D) $FF ↪ @sigma_functord_sec $K $R $D $FF;'
        }
    };
};

const localCoreName = (
    symbol: typeof sigmaProjectionPullback
): string => {
    const link = CORE_LF_SCALE_STRESS_2A_LINKAGE.entries.find(
        candidate =>
            candidate.symbol.moduleId === symbol.moduleId &&
            candidate.symbol.name === symbol.name
    );
    if (link === undefined || link.kind !== 'free-declaration') {
        throw new Error(
            `FIBRED-BINDER-1 has no free Core link for ` +
            `${symbol.moduleId}.${symbol.name}`
        );
    }
    return link.coreName;
};

export const CORE_CATEGORICAL_FIBRED_BINDER_CORE_NAMES =
Object.freeze({
    displayedFamilyClassifier: localCoreName(
        CORE_LF_SCALE_STRESS_2A_MODULE.declarations[0].symbol
    ),
    sigmaProjectionPullback:
        localCoreName(sigmaProjectionPullback),
    sigmaFunctordSection: 'emdash_v3_2_displayed_chain_1a_sigma_functord_sec',
    sigmaFunctordSectionFunctor: 'emdash_v3_2_fibred_binder_sigma_functord_sec_func'
});

const proofPhase = CORE_LF_SCALE_STRESS_2A_PLAN.phases.find(
    (
        phase
    ): phase is CoreLfMixedProofPhase => phase.kind === 'proof'
);

if (proofPhase === undefined) {
    throw new Error(
        'FIBRED-BINDER-1 lost the SCALE-STRESS-2A proof phase'
    );
}

// Retain the historical stress program only in its isolated test. The active
// closure reuses its declarations and has no Sigma/Pi classifier equality.
const activeModule = createCoreLfModuleSpec({
    ...CORE_LF_SCALE_STRESS_2A_MODULE,
    revision: CORE_CATEGORICAL_FIBRED_BINDER_TRANSFER_REVISION,
    fragmentId: 'categorical-fibred-binder-forward-section',
    sourceSha256: CORE_CATEGORICAL_FIBRED_BINDER_SOURCE_SHA256,
    externalSymbols: [
        ...CORE_LF_SCALE_STRESS_2A_MODULE.externalSymbols,
        ...[functorClassifier, functorObject].map(symbol => ({
            symbol, availability: 'earlier-fragment' as const
        }))
    ],
    declarations: [
        ...CORE_LF_SCALE_STRESS_2A_MODULE.declarations,
        ...[sigmaSection, sigmaSectionFunctor].map((symbol, i) => ({
            order: i + 2,
            symbol,
            type: forwardType(i === 1),
            body: coreLfTransferAbsentBody(),
            modifiers: { visibility: 'public' as const, rigidity: 'injective' as const,
                sourceOpacity: 'opaque' as const },
            provenance: { authorityPath: 'emdash2/emdash3_2.lp',
                sourceFragment: `injective symbol ${symbol.name} [K : Cat]` }
        }))
    ],
    proofRules: [],
    runtimeRules: [forwardObjectRule()]
});
const activePolicy = createCoreLfTransferPolicyOverlay(activeModule, {
    revision: 'FIBRED-BINDER-1-EXPLICIT-SIGMA-SECTION-POLICY-2',
    moduleRevision: activeModule.revision,
    entries: [
        ...CORE_LF_SCALE_STRESS_2A_POLICY.entries.filter(
            entry => entry.target.kind !== 'proof-rule'
        ),
        ...[sigmaSection, sigmaSectionFunctor].map((symbol, i) => ({
            order: i + 2, target: { kind: 'declaration' as const, symbol },
            policy: 'opaque-signature' as const,
            evidence: 'Existing native forward section owner, without classifier retyping'
        })),
        { order: 4, target: { kind: 'runtime-rule' as const,
            id: 'categorical.sigma-section.forward-object' },
        policy: 'runtime-rewrite' as const, evidence: 'Existing whole forward functor object projection' }
    ]
});
const activePlan = planCoreLfMixedPhases(activeModule, activePolicy);
export const CORE_CATEGORICAL_FIBRED_BINDER_FORWARD_LINKAGE =
    createCoreLfMixedDeclarationLinkage(activePlan, {
        revision: 'FIBRED-BINDER-1-FORWARD-SECTION-LINKAGE-2',
        moduleRevision: activeModule.revision,
        entries: [
            ...CORE_LF_SCALE_STRESS_2A_LINKAGE.entries,
            ...[functorClassifier, functorObject].map(symbol => {
                const link = CORE_DIRECTED_CONTINUATION_TRANSFER_LINKAGE.entries.find(
                    entry => entry.symbol.moduleId === symbol.moduleId && entry.symbol.name === symbol.name);
                if (!link) throw new Error(`Missing forward section dependency ${symbol.name}`);
                return link;
            }),
            { symbol: sigmaSection, kind: 'free-declaration' as const,
                coreName: CORE_CATEGORICAL_FIBRED_BINDER_CORE_NAMES.sigmaFunctordSection,
                backendName: sigmaSection.name },
            { symbol: sigmaSectionFunctor, kind: 'free-declaration' as const,
                coreName: CORE_CATEGORICAL_FIBRED_BINDER_CORE_NAMES.sigmaFunctordSectionFunctor,
                backendName: sigmaSectionFunctor.name }
        ].map((entry, order) => ({ ...entry, order }))
    });
const emptyProofModule = createCoreLfModuleSpec({
    ...proofPhase.module,
    revision: 'FIBRED-BINDER-1-NO-CLASSIFIER-EQUALITY-2',
    sourceSha256: CORE_CATEGORICAL_FIBRED_BINDER_SOURCE_SHA256,
    proofRules: []
});
const emptyProofPolicy = createCoreLfTransferPolicyOverlay(emptyProofModule, {
    revision: 'FIBRED-BINDER-1-NO-CLASSIFIER-EQUALITY-POLICY-2',
    moduleRevision: emptyProofModule.revision,
    entries: []
});

export interface CoreCategoricalFibredBinderClassifiers {
    readonly direct: KernelExpression;
    readonly nested: KernelExpression;
}

/**
 * Construct both stable classifier presentations without identifying them.
 */
export function coreCategoricalFibredBinderClassifiers(
    base: KernelExpression,
    sourceFamily: KernelExpression,
    targetFamily: KernelExpression,
    nodeProvenance: Provenance
): CoreCategoricalFibredBinderClassifiers {
    const sigma = kernelCall(
        kernelFree(
            CORE_DIRECTED_1A_PRIMITIVE_NAMES['sigma-category'],
            nodeProvenance
        ),
        [
            { plicity: 'implicit', value: base },
            { plicity: 'explicit', value: sourceFamily }
        ],
        nodeProvenance
    );
    const pullback = kernelCall(
        kernelFree(
            CORE_CATEGORICAL_FIBRED_BINDER_CORE_NAMES
                .sigmaProjectionPullback,
            nodeProvenance
        ),
        [
            { plicity: 'implicit', value: base },
            { plicity: 'explicit', value: sourceFamily },
            { plicity: 'explicit', value: targetFamily }
        ],
        nodeProvenance
    );
    return Object.freeze({
        direct: kernelCall(
            kernelFree(
                CORE_DIRECTED_1A_PRIMITIVE_NAMES[
                    'displayed-functor-category'
                ],
                nodeProvenance
            ),
            [
                { plicity: 'implicit', value: base },
                { plicity: 'explicit', value: sourceFamily },
                { plicity: 'explicit', value: targetFamily }
            ],
            nodeProvenance
        ),
        nested: kernelApplication(
            'section-category',
            [
                { value: sigma },
                { value: pullback }
            ],
            nodeProvenance
        )
    });
}

export const CORE_CATEGORICAL_FIBRED_BINDER_TRANSFER_BOUNDARY =
Object.freeze({
    status: 'root-only-existing-authority-binder-closure',
    contractRevision:
        CORE_CATEGORICAL_FIBRED_BINDER_CONTRACT.revision,
    reusedRepresentation:
        'SCALE-STRESS-2A-REPRESENTATION-1',
    declarationNames: Object.freeze([
        'Catd',
        'Sigma_proj1_pullback_catd',
        'sigma_functord_sec',
        'sigma_functord_sec_func'
    ]),
    proofRuleIds: Object.freeze([] as string[]),
    declarationCount: 4,
    proofRuleCount: 0,
    runtimeRuleCount: 3,
    inheritedRuntimeRuleIds: Object.freeze(['categorical.composition.object.delta']),
    transferredRuntimeRuleIds: Object.freeze([
        'categorical.displayed-functor-composition.point',
        'categorical.family-coefficient.composition',
        'categorical.sigma-section.forward-object'
    ]),
    newMathematicalOwnerCount: 0,
    newMathematicalRuntimeRuleCount: 0,
    newMathematicalProofRuleCount: 0,
    proofTimeComparisonInstalled: false,
    runtimeClassifierCollapseInstalled: false,
    doesNotProvide: Object.freeze([
        'new-kernel-owner-or-rule',
        'runtime-Pi-to-Functord-collapse',
        'displayed-transfor-binder',
        'general-dependent-displayed-bracket',
        'browser-profile',
        'bulk-transfer'
    ])
});

export interface CoreCategoricalFibredBinderCompilation {
    readonly prerequisite:
        CoreCategoricalFibredStructureCompilation;
    readonly mixed: CoreLfCompiledMixedModule;
    readonly compiled: CoreLfCompiledDeclarationModule;
    readonly declarationContext:
        CoreLfCompiledMixedModule['declarations'];
    readonly proofProgram:
        CoreLfCompiledProofProgram | CoreLfComposedProofProgram;
    readonly runtimeFragment: CoreLfCompiledRuntimeFragment;
    readonly runtime: CoreLfCompiledRuntimeProgram;
    readonly composedRuntime: CoreLfComposedRuntimeProgram;
}

export function compileCoreCategoricalFibredBinderTransfer():
CoreCategoricalFibredBinderCompilation {
    validateCoreCategoricalFibredBinderContract();
    const prerequisite =
        compileCoreCategoricalFibredStructureTransfer();
    const runtimeFragment = compileCoreLfRuntimeFragment(
        CORE_CATEGORICAL_FIBRED_BINDER_RUNTIME_MODULE,
        CORE_CATEGORICAL_FIBRED_BINDER_RUNTIME_POLICY,
        prerequisite.declarationContext,
        {
            dependencies: [{
                relation: 'earlier-fragment',
                fragment: prerequisite.runtimeFragment
            }]
        }
    );
    const mixed = compileCoreLfMixedPhases(
        activePlan,
        CORE_CATEGORICAL_FIBRED_BINDER_FORWARD_LINKAGE,
        {
            initialDeclarations: prerequisite.declarationContext,
            runtimeDependencies: [{ relation: 'earlier-fragment', fragment: runtimeFragment }]
        }
    );
    const declarationPhases = mixed.phases.filter(
        phase => phase.kind === 'declaration'
    );
    const compiled =
        declarationPhases.at(-1)?.declarations;
    if (compiled === undefined) {
        throw new Error(
            'FIBRED-BINDER-1 did not compile its declaration/proof closure'
        );
    }
    const proofProgram = compileCoreLfProofProgram(
        emptyProofModule, emptyProofPolicy, mixed.declarations,
        { runtimeProgram: mixed.latestRuntime?.runtime }
    );
    const wholeRuntime = mixed.latestRuntime;
    if (!wholeRuntime) throw new Error('Missing forward section runtime');
    return Object.freeze({
        prerequisite,
        mixed,
        compiled,
        declarationContext: mixed.declarations,
        proofProgram,
        runtimeFragment: wholeRuntime,
        runtime: wholeRuntime.localProgram,
        composedRuntime: wholeRuntime.runtime
    });
}

/**
 * Provide ordinary comparison in a descendant environment without the
 * retired Sigma/Pi classifier equality. No proof rule is installed here.
 */
export function compileCoreCategoricalFibredBinderProof(
    compilation: CoreCategoricalFibredBinderCompilation,
    environment: CoreLfDeclarationEnvironment
): CoreLfCompiledProofProgram {
    return compileCoreLfProofProgram(
        emptyProofModule,
        emptyProofPolicy,
        {
            environment,
            declaration: symbol =>
                compilation.declarationContext.declaration(symbol)
        },
        {
            runtimeProgram: compilation.composedRuntime
        }
    );
}
