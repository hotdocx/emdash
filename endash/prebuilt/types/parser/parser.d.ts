/**
 * Zero-Dependency Lean 4-Compatible + Functorial Recursive-Descent & Pratt Parser
 * for `.en` Modules, Expressions, Patterns & Tactics (`endash/src/parser/parser.ts`).
 */
import { OperatorTable } from './pratt';
import { SurfaceCommand, SurfaceExpr, SurfaceModule, SurfaceTactic } from './surface_ast';
interface ParseContextOpts {
    /** Minimum column strictly greater than enclosing block/field indentation when inside `where`/`by`/`match`. */
    readonly minLineCol?: number;
    /** Disallow consuming `|` at top level (inside `match` or `cases`/`induction` arms). */
    readonly stopAtPipe?: boolean;
}
export declare class EndashParser {
    private readonly tokens;
    private readonly source;
    private readonly file;
    private pos;
    private _instCounter;
    private readonly _universeVars;
    readonly operators: OperatorTable;
    constructor(source: string, file?: string, operators?: OperatorTable);
    private peek;
    private prev;
    private atEof;
    private advance;
    private fail;
    private isKeyword;
    private isPunct;
    private isOp;
    private matchKeyword;
    private matchPunct;
    private expectKeyword;
    private expectPunct;
    private expectIdent;
    private parseDottedName;
    parseImportPrefix(): Extract<SurfaceCommand, {
        tag: 'sc-import';
    }>[];
    parseModule(): SurfaceModule;
    parseStandaloneExpr(): SurfaceExpr;
    parseStandaloneTactics(): readonly SurfaceTactic[];
    private parseCommandList;
    private parseAttributes;
    private parseCommand;
    private parseTypeBeforeWhere;
    private parseTypeBeforeWhereOrAssign;
    private isTopCommandStart;
    private parseStructureFields;
    private parseInstanceFields;
    private parseBinderList;
    private looksLikeParenBinderGroup;
    private parseParenBinderGroup;
    private parseBraceBinderGroup;
    private parseBracketInstanceBinder;
    private hasOrderedBinders;
    private parseBunchedStages;
    parseExpr(opts: ParseContextOpts): SurfaceExpr;
    private shouldStopAtLineBoundary;
    private parsePrattExpr;
    private parseLeadExpr;
    private looksLikeBarePiTelescope;
    private parseUniverseLiteral;
    private parseLevelAtom;
    private parseLevelExpr;
    private looksLikeParenLevelExpr;
    private parseCalcChain;
    private parseAppTail;
    private canStartArg;
    private parseOptionalUnivParams;
    private withScopedUnivParams;
    private parsePostfixAtom;
    private parsePrimaryAtom;
    private parseMatchExpr;
    private parsePattern;
    private parseLeadPattern;
    private canStartAtomPattern;
    private parseAtomPattern;
    private parseTacticSeq;
    private parseSingleTactic;
    private parseTacticArms;
}
export declare function parseEnModule(source: string, file?: string, operators?: OperatorTable): SurfaceModule;
export declare function parseEnExpr(source: string, file?: string, operators?: OperatorTable): SurfaceExpr;
export declare function parseEnTactics(source: string, file?: string, operators?: OperatorTable): readonly SurfaceTactic[];
export {};
