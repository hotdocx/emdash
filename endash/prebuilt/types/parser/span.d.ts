/**
 * Zero-Dependency Source Locations & Parse Diagnostics (`endash/src/parser/span.ts`).
 */
export interface SourcePos {
    /** 0-based UTF-16 code-unit offset into `source`. */
    readonly offset: number;
    /** 1-based line number. */
    readonly line: number;
    /** 1-based column number. */
    readonly column: number;
}
export interface SourceSpan {
    readonly file: string;
    readonly start: SourcePos;
    readonly end: SourcePos;
}
export declare function mkPos(offset: number, line: number, column: number): SourcePos;
export declare function mkSpan(file: string, start: SourcePos, end: SourcePos): SourceSpan;
export declare function mergeSpans(a: SourceSpan, b: SourceSpan): SourceSpan;
export declare function formatSpan(span: SourceSpan): string;
export type EndashParseErrorCode = 'LEX_ERROR' | 'UNCLOSED_COMMENT' | 'UNEXPECTED_TOKEN' | 'UNEXPECTED_EOF' | 'INVALID_UNIVERSE_LEVEL' | 'INVALID_BINDER' | 'INVALID_PATTERN' | 'INVALID_TACTIC' | 'INVALID_COMMAND' | 'INVALID_PRECEDENCE';
export declare class EndashParseError extends Error {
    readonly code: EndashParseErrorCode;
    readonly span: SourceSpan;
    constructor(code: EndashParseErrorCode, span: SourceSpan, message: string, sourceText?: string);
}
