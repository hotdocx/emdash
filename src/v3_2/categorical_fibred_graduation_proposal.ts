/**
 * FIBRED-GRADUATE-1 executable architecture assessment.
 *
 * The proposal distinguishes the demonstrated, mechanically reusable
 * TypeScript compilation/transfer architecture from remaining mathematical
 * owner design, general displayed-syntax discovery, bulk acquisition, and
 * product promotion. It installs no semantic authority.
 */

import {
    CORE_CATEGORICAL_COMPREHENSION_TRANSFER_BOUNDARY
} from './categorical_comprehension_transfer';
import {
    CORE_CATEGORICAL_CONTEXT_DEPENDENCY_REVISION
} from './categorical_context_dependencies';
import {
    CORE_CATEGORICAL_FIBRED_BINDER_TRANSFER_BOUNDARY
} from './categorical_fibred_binder_transfer';
import {
    CORE_CATEGORICAL_FIBRED_DEPENDENT_TARGET_TRANSFER_BOUNDARY
} from './categorical_fibred_dependent_target_transfer';
import {
    CORE_CATEGORICAL_FIBRED_PRODUCT_TRANSFER_BOUNDARY
} from './categorical_fibred_product_transfer';
import {
    CORE_CATEGORICAL_FIBRED_STRUCTURE_TRANSFER_BOUNDARY
} from './categorical_fibred_structure_transfer';
import {
    CORE_CATEGORICAL_FIBRED_TRANSFD_TRANSFER_BOUNDARY
} from './categorical_fibred_transfd_transfer';
import {
    CORE_CATEGORICAL_FIBRED_WEAKEN_REINDEX_TRANSFER_BOUNDARY
} from './categorical_fibred_weaken_reindex_transfer';
import {
    CORE_CATEGORICAL_GROUPED_SEQUENTIAL_CONTRACT
} from './categorical_grouped_sequential_contract';
import {
    CORE_CATEGORICAL_FIBRED_BINDER_PROGRAM_REVISION,
    CORE_CATEGORICAL_FIBRED_DEPENDENT_TARGET_PROGRAM_REVISION,
    CORE_CATEGORICAL_FIBRED_PRODUCT_PROGRAM_REVISION,
    CORE_CATEGORICAL_FIBRED_STRUCTURE_PROGRAM_REVISION,
    CORE_CATEGORICAL_FIBRED_TRANSFD_PROGRAM_REVISION,
    CORE_CATEGORICAL_FIBRED_WEAKEN_REINDEX_PROGRAM_REVISION,
    CORE_CATEGORICAL_GROUPED_SEQUENTIAL_PROGRAM_REVISION,
    CORE_CATEGORICAL_PROGRAM_REVISION
} from './categorical_program';

const deepFreeze = <T>(value: T): T => {
    if (
        value !== null &&
        typeof value === 'object' &&
        !Object.isFrozen(value)
    ) {
        Reflect.ownKeys(value as object).forEach(key =>
            deepFreeze((value as Record<PropertyKey, unknown>)[key])
        );
        Object.freeze(value);
    }
    return value;
};

const rawProposal = {
    revision: 'FIBRED-GRADUATE-1-PROPOSAL-1',
    row: 'FIBRED-GRADUATE-1',
    status:
        'proposal-awaiting-h-dttlf-usability-fibred-graduate',
    reviewGate: 'H-DTTLF-USABILITY-FIBRED-GRADUATE',
    foundationMigration: 'docs/EMDASH_FOUNDATIONS_FRONTEND_MIGRATION_PLAN.md',
    decisionId: 'D-DTTLF-USABILITY-008',
    recommendation: {
        verdict:
            'approve-qualified-fibred-context-architecture',
        settledClaim:
            'dependency-aware-contextual-lowering-plus-' +
            'qualification-guided-generic-transfer',
        scope:
            'demonstrated-active-v3.2-existing-authority-envelope',
        mechanicallyScalableWithinScope: true,
        automaticWholeDevelopmentImportClaimed: false,
        generalDisplayedBracketComplete: false,
        finalEndUserNotationSettled: false,
        semanticAuthorityAuthorized: false,
        productProfilePromotionAuthorized: false
    },
    settledArchitecture: [
        'outer-dependent-lf-with-locally-nameless-explicit-core',
        'backend-neutral-core-and-typescript-checker-evaluator',
        'one-shot-typed-typescript-callback-reification',
        'dependency-graph-derived-from-stored-contextual-core',
        'finite-source-ordered-declaration-and-rule-composition',
        'generic-declaration-runtime-proof-transfer-engines',
        'runtime-and-proof-conversion-remain-distinct',
        'qualification-guided-owner-and-rule-selection',
        'direct-typed-typescript-construction-is-default-acquisition',
        'lambdapi-is-authority-and-bounded-conformance-oracle'
    ],
    compilationPipeline: [
        'typed-typescript-callback-or-explicit-constructor',
        'opaque-contextual-slots-and-classifiers',
        'immutable-first-order-locally-nameless-contextual-ir',
        'dependency-analysis-and-presentation-selection',
        'ordinary-or-fibred-contextual-lowering',
        'backend-neutral-explicit-emdash-core',
        'generic-typescript-lf-checking-and-evaluation',
        'bounded-active-lambdapi-conformance'
    ],
    demonstratedFrontendEnvelope: {
        outerLf: [
            'dependent-pi-and-lambda',
            'scoped-callback-builder',
            'beta-delta-and-reviewed-runtime-conversion'
        ],
        ordinaryCategorical: [
            'functorial-identity-constant-composition',
            'weakening-contraction-exchange',
            'typed-pairing-evaluation-and-nested-product-context',
            'classifier-directed-object-and-arrow-application'
        ],
        dependencyPlanning: [
            'finite-ordered-contexts',
            'genuine-dependency-chains',
            'independent-sibling-blocks',
            'sequential-pullback-intent',
            'grouped-displayed-product-intent',
            'dependency-sensitive-exchange-rejection'
        ],
        displayedProductAndStructure: [
            'pointwise-product-fibres',
            'same-base-arrow-product-action',
            'displayed-left-and-right-projections',
            'displayed-pairing-and-two-beta-laws',
            'derived-sibling-swap-and-diagonal'
        ],
        comprehensionAndGrouping: [
            'asymmetric-pullback-totalization',
            'finite-sequential-sigma-extension',
            'finite-independent-sibling-product-fold',
            'object-level-sequential-grouped-conformance'
        ],
        displayedBinders: [
            'fd-identity-eta-and-finite-composition',
            'nd-closed-coherent-component-eta',
            'displayed-component-and-fibre-point-application',
            'one-qualified-higher-naturality-cell'
        ],
        weakeningAndReindexing: [
            'closed-section-displayed-weakening',
            'contextual-hidden-base-index',
            'displayed-functor-pullback-hom-action',
            'point-computation-and-direct-eta-stability'
        ],
        dependentTarget: [
            'contravariant-category-family',
            'pullback-internal-pi-motive',
            'genuinely-fibre-dependent-target-family',
            'eight-step-fibre-computation',
            'total-context-dependent-section-eta'
        ]
    },
    programRevisions: [
        CORE_CATEGORICAL_PROGRAM_REVISION,
        CORE_CATEGORICAL_FIBRED_PRODUCT_PROGRAM_REVISION,
        CORE_CATEGORICAL_FIBRED_STRUCTURE_PROGRAM_REVISION,
        CORE_CATEGORICAL_FIBRED_BINDER_PROGRAM_REVISION,
        CORE_CATEGORICAL_FIBRED_TRANSFD_PROGRAM_REVISION,
        CORE_CATEGORICAL_GROUPED_SEQUENTIAL_PROGRAM_REVISION,
        CORE_CATEGORICAL_FIBRED_WEAKEN_REINDEX_PROGRAM_REVISION,
        CORE_CATEGORICAL_FIBRED_DEPENDENT_TARGET_PROGRAM_REVISION
    ],
    transferEvidence: {
        accounting:
            'cumulative-slice-entry-counts-with-deliberate-' +
            'prerequisite-overlap-not-unique-library-counts',
        rows: [
            {
                id: 'fibred-product',
                declarationSlots: 12,
                runtimeRuleSlots: 35,
                proofRuleSlots: 0,
                newMathematicalOwners: 0,
                newMathematicalRuntimeRules: 2,
                genericEnginesOnly: true
            },
            {
                id: 'comprehension',
                declarationSlots: 3,
                runtimeRuleSlots: 4,
                proofRuleSlots: 0,
                newMathematicalOwners: 1,
                newMathematicalRuntimeRules: 2,
                genericEnginesOnly: true
            },
            {
                id: 'fibred-structure',
                declarationSlots: 6,
                runtimeRuleSlots: 15,
                proofRuleSlots: 0,
                newMathematicalOwners: 3,
                newMathematicalRuntimeRules: 11,
                genericEnginesOnly: true
            },
            {
                id: 'fibred-binder',
                declarationSlots: 4,
                runtimeRuleSlots: 4,
                proofRuleSlots: 0,
                newMathematicalOwners: 0,
                newMathematicalRuntimeRules: 0,
                genericEnginesOnly: true
            },
            {
                id: 'displayed-transfor',
                declarationSlots: 8,
                runtimeRuleSlots: 19,
                proofRuleSlots: 1,
                newMathematicalOwners: 0,
                newMathematicalRuntimeRules: 1,
                genericEnginesOnly: true
            },
            {
                id: 'weakening-reindexing',
                declarationSlots: 6,
                runtimeRuleSlots: 7,
                proofRuleSlots: 0,
                newMathematicalOwners: 0,
                newMathematicalRuntimeRules: 0,
                genericEnginesOnly: true
            },
            {
                id: 'dependent-target',
                declarationSlots: 11,
                runtimeRuleSlots: 11,
                proofRuleSlots: 1,
                newMathematicalOwners: 0,
                newMathematicalRuntimeRules: 0,
                genericEnginesOnly: true
            }
        ],
        cumulativeSliceCounts: {
            representativeSlices: 7,
            declarationSlots: 50,
            runtimeRuleSlots: 95,
            proofRuleSlots: 2,
            newMathematicalOwners: 4,
            newMathematicalRuntimeRules: 16
        },
        genericMechanismsExercised: [
            'opaque-signatures',
            'transparent-definitions',
            'runtime-rewrite-rules',
            'proof-unification-rules',
            'proof-assisted-runtime-subject-validation',
            'source-order-dependency-composition',
            'typed-pattern-wildcard-inferred-slots',
            'mixed-runtime-proof-programs',
            'runtime-proof-non-collapse',
            'provenance-bearing-negative-diagnostics'
        ],
        perOwnerCheckerBranchesAdded: 0,
        perOwnerEvaluatorBranchesAdded: 0,
        externalSubjectOracleRequired: false,
        entireRemainingCorpusThroughputBenchmarked: false
    },
    residualGaps: {
        frontendAndErgonomics: [
            'general-dependent-displayed-bracket-and-coherence-synthesis',
            'arbitrary-fd-and-nd-callback-body-lowering',
            'dependent-chain-context-exchange-and-transport',
            'whole-displayed-functor-laxity-and-higher-action-surface',
            'contravariant-and-object-only-binder-ergonomics',
            'final-notation-and-error-message-discovery'
        ],
        mathematicalOwnerOrTheoremWork: [
            'sigma-introduction-arrow-action',
            'generic-total-category-pullback-or-comparison',
            'sequential-grouped-total-category-equivalence',
            'raw-product-reindexing-kernel-equality',
            'internal-pi-arrow-action',
            'groupoidal-specialization-and-closure'
        ],
        coverageAndAcquisition: [
            'remaining-70-root-command-inventory',
            'remaining-83-extension-declaration-inventory',
            'end-to-end-whole-corpus-throughput-measurement',
            'optional-parser-or-generator-only-if-later-justified'
        ],
        productAndMetatheory: [
            'browser-or-deployed-profile-promotion',
            'standalone-subject-reduction',
            'termination-and-confluence',
            'performance-characterization'
        ]
    },
    acquisitionBoundary: {
        default:
            'direct-typed-typescript-transcription-or-construction',
        manualOrAgentTranscriptionFeasibleInPrinciple: true,
        lambdapiStringParserArchitecturallyRequired: false,
        parserStatus: 'optional-deferred-experiment',
        bulkTransferAuthorizedByGraduation: false
    },
    trustBoundary: {
        mathematicalAuthority: 'active-handwritten-lambdapi-v3.2',
        productionPath:
            'typescript-surface-to-explicit-core-to-typescript-kernel',
        productionLambdapiDependency: false,
        lambdapiRole:
            'optional-emission-backend-and-required-conformance-oracle',
        frozenMvpProfile: 'unchanged',
        reviewedDirectedProfile: 'unchanged',
        browserEntryPoint: 'excluded',
        proposalVisibility: 'root-only'
    },
    claimBoundary: {
        architecture:
            'settled-and-mechanically-scalable-only-for-' +
            'demonstrated-existing-authority-envelope',
        generalDisplayedLanguage: 'withheld',
        automaticWholeDevelopmentTransfer: 'withheld',
        completeCategoricalDtt: 'withheld',
        completeGroupoidalDtt: 'withheld',
        finalProductUsability: 'withheld',
        finalTextualSyntax: 'withheld',
        ownerOrProfileAuthority: 'withheld'
    },
    validationEvidence: {
        contextRevision: CORE_CATEGORICAL_CONTEXT_DEPENDENCY_REVISION,
        latestImplementationCheckpoint:
            '90b79b8b367f40993f788669b3c7823886111ea2',
        rootTypeScriptGate:
            '795-tests-749-pass-46-intentional-skip-zero-fail',
        liveConformanceGate:
            '19-judgments-three-frozen-files-global-60-second-pass',
        activeKernelGate:
            '41-files-strict-0-47-29-audit-and-catalog-fresh',
        runnableDemos: [
            'demo:categorical-bracket',
            'demo:categorical-dependent',
            'demo:categorical-comprehension',
            'demo:categorical-fibred-product',
            'demo:categorical-fibred-structure',
            'demo:categorical-fibred-binder',
            'demo:categorical-fibred-transfd',
            'demo:categorical-grouped-sequential',
            'demo:categorical-fibred-weaken-reindex',
            'demo:categorical-fibred-dependent-target'
        ]
    },
    decisionEffects: {
        recordsQualifiedArchitectureGraduation: true,
        addsLambdapiOwnerOrRule: false,
        changesCoreSemantics: false,
        promotesBrowserOrDeployedProfile: false,
        resumesBulkTransfer: false,
        selectsParserOrGenerator: false,
        completesGeneralDisplayedSyntax: false,
        authorizesExternalOrDestructiveGitAction: false,
        nextImplementationStillRequiresBoundedPlanRow: true
    },
    decisionQuestion:
        'Approve H-DTTLF-USABILITY-FIBRED-GRADUATE/' +
        'D-DTTLF-USABILITY-008 as proposed: treat the backend-neutral, ' +
        'dependency-aware contextual-lowering and qualification-guided ' +
        'generic transfer architecture as settled and mechanically ' +
        'scalable for the demonstrated active-v3.2 existing-authority ' +
        'envelope, while retaining arbitrary displayed bracket/coherence ' +
        'synthesis, missing arrow/total/groupoidal mathematics, full ' +
        'remaining-library acquisition, final notation, metatheory, and ' +
        'browser/deployed promotion as separate work; this decision adds ' +
        'no semantic owner or rule and authorizes no profile promotion or ' +
        'bulk transfer?'
} as const;

export type CoreCategoricalFibredGraduationProposalInput =
    typeof rawProposal;

export type CoreCategoricalFibredGraduationProposalErrorCode =
    | 'FIBRED_GRADUATION_EVIDENCE_DRIFT'
    | 'FIBRED_GRADUATION_AUTHORITY_DRIFT'
    | 'FIBRED_GRADUATION_RECOMMENDATION_DRIFT';

export class CoreCategoricalFibredGraduationProposalError
extends Error {
    constructor(
        public readonly code:
            CoreCategoricalFibredGraduationProposalErrorCode,
        message: string
    ) {
        super(message);
        this.name = 'CoreCategoricalFibredGraduationProposalError';
    }
}

export const CORE_CATEGORICAL_FIBRED_GRADUATION_PROPOSAL =
    deepFreeze(rawProposal);

const sameData = (left: unknown, right: unknown): boolean =>
    JSON.stringify(left) === JSON.stringify(right);

const actualTransferRows = () => [
    {
        id: 'fibred-product',
        declarationSlots:
            CORE_CATEGORICAL_FIBRED_PRODUCT_TRANSFER_BOUNDARY
                .existingPrerequisiteDeclarationCount,
        runtimeRuleSlots:
            CORE_CATEGORICAL_FIBRED_PRODUCT_TRANSFER_BOUNDARY
                .runtimeRuleCount,
        proofRuleSlots: 0,
        newMathematicalOwners:
            CORE_CATEGORICAL_FIBRED_PRODUCT_TRANSFER_BOUNDARY
                .newMathematicalOwnerCount,
        newMathematicalRuntimeRules:
            CORE_CATEGORICAL_FIBRED_PRODUCT_TRANSFER_BOUNDARY
                .newRuntimeRuleCount,
        genericEnginesOnly:
            CORE_CATEGORICAL_FIBRED_PRODUCT_TRANSFER_BOUNDARY
                .allEntriesUseGenericTransferEngines
    },
    {
        id: 'comprehension',
        declarationSlots:
            CORE_CATEGORICAL_COMPREHENSION_TRANSFER_BOUNDARY
                .declarationNames.length,
        runtimeRuleSlots:
            CORE_CATEGORICAL_COMPREHENSION_TRANSFER_BOUNDARY
                .runtimeRuleCount,
        proofRuleSlots: 0,
        newMathematicalOwners:
            CORE_CATEGORICAL_COMPREHENSION_TRANSFER_BOUNDARY
                .newMathematicalOwnerCount,
        newMathematicalRuntimeRules:
            CORE_CATEGORICAL_COMPREHENSION_TRANSFER_BOUNDARY
                .newOwnerRuntimeRuleCount,
        genericEnginesOnly:
            CORE_CATEGORICAL_COMPREHENSION_TRANSFER_BOUNDARY
                .allEntriesUseGenericTransferEngines
    },
    {
        id: 'fibred-structure',
        // Preserve the representative operation scope: generic id now precedes
        // its first actual definition consumer but belongs to the shared prerequisite.
        declarationSlots:
            CORE_CATEGORICAL_FIBRED_STRUCTURE_TRANSFER_BOUNDARY.declarationCount -
            CORE_CATEGORICAL_FIBRED_STRUCTURE_TRANSFER_BOUNDARY.relocatedPrerequisiteDeclarationNames.length,
        runtimeRuleSlots:
            CORE_CATEGORICAL_FIBRED_STRUCTURE_TRANSFER_BOUNDARY
                .runtimeRuleCount,
        proofRuleSlots: 0,
        newMathematicalOwners:
            CORE_CATEGORICAL_FIBRED_STRUCTURE_TRANSFER_BOUNDARY
                .newMathematicalOwnerCount,
        newMathematicalRuntimeRules:
            CORE_CATEGORICAL_FIBRED_STRUCTURE_TRANSFER_BOUNDARY
                .newRuntimeRuleCount,
        genericEnginesOnly:
            CORE_CATEGORICAL_FIBRED_STRUCTURE_TRANSFER_BOUNDARY
                .allEntriesUseGenericTransferEngines
    },
    {
        id: 'fibred-binder',
        declarationSlots:
            CORE_CATEGORICAL_FIBRED_BINDER_TRANSFER_BOUNDARY
                .declarationCount,
        // This representative scope still consumes ordinary composition;
        // its duplicate local rule moved to the earlier product owner.
        runtimeRuleSlots:
            CORE_CATEGORICAL_FIBRED_BINDER_TRANSFER_BOUNDARY.runtimeRuleCount +
            CORE_CATEGORICAL_FIBRED_BINDER_TRANSFER_BOUNDARY.inheritedRuntimeRuleIds.length,
        proofRuleSlots:
            CORE_CATEGORICAL_FIBRED_BINDER_TRANSFER_BOUNDARY
                .proofRuleCount,
        newMathematicalOwners:
            CORE_CATEGORICAL_FIBRED_BINDER_TRANSFER_BOUNDARY
                .newMathematicalOwnerCount,
        newMathematicalRuntimeRules:
            CORE_CATEGORICAL_FIBRED_BINDER_TRANSFER_BOUNDARY
                .newMathematicalRuntimeRuleCount,
        genericEnginesOnly: true
    },
    {
        id: 'displayed-transfor',
        declarationSlots:
            CORE_CATEGORICAL_FIBRED_TRANSFD_TRANSFER_BOUNDARY.declarationCount +
            CORE_CATEGORICAL_FIBRED_TRANSFD_TRANSFER_BOUNDARY.inheritedDeclarationNames.length,
        runtimeRuleSlots:
            CORE_CATEGORICAL_FIBRED_TRANSFD_TRANSFER_BOUNDARY
                .runtimeRuleCount,
        proofRuleSlots:
            CORE_CATEGORICAL_FIBRED_TRANSFD_TRANSFER_BOUNDARY
                .proofRuleCount,
        newMathematicalOwners:
            CORE_CATEGORICAL_FIBRED_TRANSFD_TRANSFER_BOUNDARY
                .newMathematicalOwnerCount,
        newMathematicalRuntimeRules:
            CORE_CATEGORICAL_FIBRED_TRANSFD_TRANSFER_BOUNDARY
                .newMathematicalRuntimeRuleCount,
        genericEnginesOnly:
            CORE_CATEGORICAL_FIBRED_TRANSFD_TRANSFER_BOUNDARY
                .allEntriesUseGenericTransferEngines
    },
    {
        id: 'weakening-reindexing',
        declarationSlots:
            CORE_CATEGORICAL_FIBRED_WEAKEN_REINDEX_TRANSFER_BOUNDARY
                .declarationCount,
        runtimeRuleSlots:
            CORE_CATEGORICAL_FIBRED_WEAKEN_REINDEX_TRANSFER_BOUNDARY
                .runtimeRuleCount,
        proofRuleSlots:
            CORE_CATEGORICAL_FIBRED_WEAKEN_REINDEX_TRANSFER_BOUNDARY
                .proofRuleCount,
        newMathematicalOwners:
            CORE_CATEGORICAL_FIBRED_WEAKEN_REINDEX_TRANSFER_BOUNDARY
                .newMathematicalOwnerCount,
        newMathematicalRuntimeRules:
            CORE_CATEGORICAL_FIBRED_WEAKEN_REINDEX_TRANSFER_BOUNDARY
                .newMathematicalRuntimeRuleCount,
        genericEnginesOnly:
            CORE_CATEGORICAL_FIBRED_WEAKEN_REINDEX_TRANSFER_BOUNDARY
                .allEntriesUseGenericTransferEngines
    },
    {
        id: 'dependent-target',
        declarationSlots:
            CORE_CATEGORICAL_FIBRED_DEPENDENT_TARGET_TRANSFER_BOUNDARY
                .declarationCount,
        runtimeRuleSlots:
            CORE_CATEGORICAL_FIBRED_DEPENDENT_TARGET_TRANSFER_BOUNDARY
                .runtimeRuleCount,
        proofRuleSlots:
            CORE_CATEGORICAL_FIBRED_DEPENDENT_TARGET_TRANSFER_BOUNDARY
                .proofRuleIds.length,
        newMathematicalOwners:
            CORE_CATEGORICAL_FIBRED_DEPENDENT_TARGET_TRANSFER_BOUNDARY
                .newMathematicalOwnerCount,
        newMathematicalRuntimeRules:
            CORE_CATEGORICAL_FIBRED_DEPENDENT_TARGET_TRANSFER_BOUNDARY
                .newMathematicalRuntimeRuleCount,
        genericEnginesOnly:
            CORE_CATEGORICAL_FIBRED_DEPENDENT_TARGET_TRANSFER_BOUNDARY
                .allEntriesUseGenericTransferEngines
    }
] as const;

export function validateCoreCategoricalFibredGraduationProposal(
    proposal: CoreCategoricalFibredGraduationProposalInput =
        CORE_CATEGORICAL_FIBRED_GRADUATION_PROPOSAL
): void {
    if (
        !sameData(proposal.transferEvidence.rows, actualTransferRows()) ||
        proposal.transferEvidence.cumulativeSliceCounts
            .representativeSlices !== 7 ||
        proposal.transferEvidence.cumulativeSliceCounts
            .declarationSlots !== 50 ||
        proposal.transferEvidence.cumulativeSliceCounts
            .runtimeRuleSlots !== 95 ||
        proposal.transferEvidence.cumulativeSliceCounts
            .proofRuleSlots !== 2 ||
        proposal.transferEvidence.cumulativeSliceCounts
            .newMathematicalOwners !== 4 ||
        proposal.transferEvidence.cumulativeSliceCounts
            .newMathematicalRuntimeRules !== 16 ||
        proposal.transferEvidence.rows.some(
            row => !row.genericEnginesOnly
        ) ||
        proposal.transferEvidence.perOwnerCheckerBranchesAdded !== 0 ||
        proposal.transferEvidence.perOwnerEvaluatorBranchesAdded !== 0 ||
        proposal.transferEvidence.externalSubjectOracleRequired ||
        CORE_CATEGORICAL_GROUPED_SEQUENTIAL_CONTRACT
            .input.minimumSiblingCount !== 2 ||
        CORE_CATEGORICAL_GROUPED_SEQUENTIAL_CONTRACT
            .objectConformance.totalCategoryEqualityClaimed ||
        proposal.validationEvidence.contextRevision !==
            CORE_CATEGORICAL_CONTEXT_DEPENDENCY_REVISION
    ) {
        throw new CoreCategoricalFibredGraduationProposalError(
            'FIBRED_GRADUATION_EVIDENCE_DRIFT',
            'The demonstrated fibred-context or generic-transfer evidence ' +
                'no longer matches the graduation proposal'
        );
    }

    if (
        proposal.recommendation.semanticAuthorityAuthorized ||
        proposal.recommendation.productProfilePromotionAuthorized ||
        proposal.acquisitionBoundary.bulkTransferAuthorizedByGraduation ||
        proposal.decisionEffects.addsLambdapiOwnerOrRule ||
        proposal.decisionEffects.changesCoreSemantics ||
        proposal.decisionEffects.promotesBrowserOrDeployedProfile ||
        proposal.decisionEffects.resumesBulkTransfer ||
        proposal.decisionEffects.selectsParserOrGenerator ||
        proposal.decisionEffects.completesGeneralDisplayedSyntax ||
        proposal.decisionEffects.authorizesExternalOrDestructiveGitAction ||
        proposal.trustBoundary.browserEntryPoint !== 'excluded'
    ) {
        throw new CoreCategoricalFibredGraduationProposalError(
            'FIBRED_GRADUATION_AUTHORITY_DRIFT',
            'The graduation proposal would grant semantic, product, bulk, ' +
                'parser, or external authority'
        );
    }

    if (
        proposal.revision !== 'FIBRED-GRADUATE-1-PROPOSAL-1' ||
        proposal.row !== 'FIBRED-GRADUATE-1' ||
        proposal.status !==
            'proposal-awaiting-h-dttlf-usability-fibred-graduate' ||
        proposal.reviewGate !==
            'H-DTTLF-USABILITY-FIBRED-GRADUATE' ||
        proposal.decisionId !== 'D-DTTLF-USABILITY-008' ||
        proposal.recommendation.verdict !==
            'approve-qualified-fibred-context-architecture' ||
        !proposal.recommendation.mechanicallyScalableWithinScope ||
        proposal.recommendation.automaticWholeDevelopmentImportClaimed ||
        proposal.recommendation.generalDisplayedBracketComplete ||
        proposal.recommendation.finalEndUserNotationSettled ||
        proposal.acquisitionBoundary
            .lambdapiStringParserArchitecturallyRequired ||
        proposal.transferEvidence
            .entireRemainingCorpusThroughputBenchmarked ||
        !proposal.decisionEffects
            .nextImplementationStillRequiresBoundedPlanRow
    ) {
        throw new CoreCategoricalFibredGraduationProposalError(
            'FIBRED_GRADUATION_RECOMMENDATION_DRIFT',
            'The qualified architecture recommendation or its claim ' +
                'boundary drifted'
        );
    }

    if (!sameData(proposal, rawProposal)) {
        throw new CoreCategoricalFibredGraduationProposalError(
            'FIBRED_GRADUATION_RECOMMENDATION_DRIFT',
            'The fibred-context graduation proposal differs from the exact ' +
                'pending recommendation'
        );
    }
}

validateCoreCategoricalFibredGraduationProposal();
