#!/usr/bin/env node
/**
 * Standalone Zero-Dependency `endash` CLI (`endash/src/cli/endash_cli.ts`).
 *
 * Subcommands:
 *   - `endash check <file-or-module> [--ordinary-paths] [--include <dir>] [--strict-axioms] [--json]`
 *   - `endash goals <file> <line>:<col> [--include <dir>] [--json]`
 *   - `endash axioms <file-or-module> [decl] [--include <dir>] [--json]`
 *   - `endash eval <file-or-module> "<expr>" [--include <dir>] [--json]`
 *   - `endash cas p1 <twist> [--field Q|F2] [--json]`
 *   - `endash cas snf "<json-matrix>" [--ring Z|Q|F2] [--json]`
 *   - `endash stdlib [--json]`
 */
export interface CliIo {
    readonly cwd?: string;
    stdout(msg: string): void;
    stderr(msg: string): void;
}
export declare function runEndashCli(argv: readonly string[], io?: Partial<CliIo>): number;
