export type MatrixDomain = 'Z' | 'Q' | 'F2';
export declare function coefficientDomain(value: unknown, fallback: MatrixDomain): MatrixDomain;
export declare function cechField(value: unknown): 'Q' | 'F2';
export declare function parseCasJson(raw: string): unknown;
export declare function certifyMatrixInput(raw: unknown, selected?: unknown): {
    ok: boolean;
    mode: string;
    ring: string;
    rows: number;
    cols: number;
    rank: number;
    invariantFactors: string[];
    divisibilityWitnesses: string[];
    matrices: {
        M: string[][];
        D: string[][];
        U: string[][];
        UInv: string[][];
        V: string[][];
        VInv: string[][];
    };
    evidence: {
        changeOfBasis: string[];
        smith: string[];
        scope: string;
    };
    kernelCertifiedAxiomFree: boolean;
};
export declare function finiteCechReport(twist: number, field?: unknown): {
    ok: boolean;
    mode: string;
    field: string;
    twist: number;
    dimH0: number;
    dimH1: number;
    eulerCharacteristic: number;
    rank: number;
    matrixShape: number[];
    finiteBlock: {
        ok: boolean;
        mode: string;
        ring: string;
        rows: number;
        cols: number;
        rank: number;
        invariantFactors: string[];
        divisibilityWitnesses: string[];
        matrices: {
            M: string[][];
            D: string[][];
            U: string[][];
            UInv: string[][];
            V: string[][];
            VInv: string[][];
        };
        evidence: {
            changeOfBasis: string[];
            smith: string[];
            scope: string;
        };
        kernelCertifiedAxiomFree: boolean;
    };
    interpretation: string;
};
