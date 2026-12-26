/**
 * Extensible Pratt Operator-Precedence Table for `.en` Surface Syntax
 * (`endash/src/parser/pratt.ts`).
 */
import { OperatorSpec, SurfaceFixity } from './surface_ast';
export declare class OperatorTable {
    private readonly _infix;
    private readonly _prefix;
    constructor(copyFrom?: OperatorTable);
    static standard(): OperatorTable;
    clone(): OperatorTable;
    register(spec: OperatorSpec): void;
    mergeImported(other: OperatorTable): void;
    getInfix(symbol: string): OperatorSpec | undefined;
    getPrefix(symbol: string): OperatorSpec | undefined;
    allSpecs(): readonly OperatorSpec[];
}
export declare function infixBindingPowers(fixity: SurfaceFixity, prec: number): readonly [number, number];
