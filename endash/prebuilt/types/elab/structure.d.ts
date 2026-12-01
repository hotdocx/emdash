/**
 * Parameterized `structure` and `class` Elaborator Macros for `endash`.
 *
 * Compiles non-recursive records and typeclasses (including `extends` parent
 * subobjects and dependent field types) directly to `SigmaGrpd`, `Unit`, and
 * `GlobalEnv` `def`s — requiring ZERO new constructors in the trusted kernel.
 *
 * Nominal Class Tagging:
 *   Every `class` (and any `nominal: true` structure) declares an opaque tag
 *   constant `C._id : Nat` via `declareTheorem` and prepends a reflexive tag
 *   component `_tag : ⟨C._id, p_1, ..., p_m⟩ = ⟨C._id, p_1, ..., p_m⟩` to its
 *   Sigma carrier:
 *     1. Nominally distinguishes structurally isomorphic classes (`LT` vs `LE`);
 *     2. Makes class type constructors injective in all parameters during NbE
 *        unification (`Functor ?F = Functor List` => `?F = List`);
 *     3. Allows `O(1)` extraction of the head class name from any evaluated `VGrpd`.
 */
import { VGrpd } from '../value';
import { ElabBinder, ElabTerm } from './elab_ast';
import { ElabEnv, StructureInfo } from './env';
export interface StructureFieldSpec {
    readonly name: string;
    readonly ty: ElabTerm;
}
export interface ParentExtendSpec {
    readonly fieldName?: string;
    readonly className: string;
    readonly ty: ElabTerm;
}
export interface DeclareStructureOptions {
    readonly name: string;
    readonly params?: readonly ElabBinder[];
    readonly extends?: readonly ParentExtendSpec[];
    readonly fields: readonly StructureFieldSpec[];
    readonly isClass?: boolean;
    /** Defaults to `true` for classes, `false` for plain structures (`Prod`, `Subtype`). */
    readonly nominal?: boolean;
    readonly ctorName?: string;
}
/**
 * If `g` is the evaluated `VGrpd` of a nominal `class` / `structure`, extract its
 * exact fully-qualified name in `O(1)` by inspecting its leading `_tag` equation.
 */
export declare function extractNominalClassName(rawG: VGrpd): string | undefined;
export declare function declareStructure(env: ElabEnv, opts: DeclareStructureOptions): StructureInfo;
export declare function declareClass(env: ElabEnv, opts: Omit<DeclareStructureOptions, 'isClass' | 'nominal'>): StructureInfo;
