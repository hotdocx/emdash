/**
 * Zero-Dependency Unicode & Layout-Aware Lexer for `.en` Surface Syntax
 * (`endash/src/parser/lexer.ts`).
 */
import { SourceSpan } from './span';
export type TokenKind = 'ident' | 'nat' | 'string' | 'hole' | 'splice' | 'keyword' | 'command' | 'punct' | 'op' | 'eof';
export interface Token {
    readonly kind: TokenKind;
    readonly text: string;
    readonly span: SourceSpan;
}
export declare function tokenize(source: string, file?: string): readonly Token[];
