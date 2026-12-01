#!/usr/bin/env node
/**
 * Zero-Dependency JSON-RPC 2.0 STDIO Model Context Protocol (MCP) Server
 * (`endash/src/mcp/endash_mcp_server.ts`).
 *
 * Exposes 5 kernel-verified agentic proof & CAS tools (`0` external npm dependencies,
 * `0 LOC` TCB delta):
 *   1. `endash_check_module` — Elaborate & kernel-check `.en` source or workspace file,
 *      enforcing `requireAxiomFree` (`default: true`) to reject `sorry`-tainted modules (`NC-12b`).
 *   2. `endash_goals_at` — Query live `goalsBefore` / `goalsAfter` at 1-based `(line, column)`.
 *   3. `endash_run_tactic_probe` — Execute interactive tactic step(s) against a theorem goal.
 *   4. `endash_cas_certify` — Compute & LCF-certify `P^1` Čech cohomology or SNF over `Z`/`Q`/`F2`.
 *   5. `endash_list_stdlib` — List all built-in stdlib modules & `.en` showcases.
 *
 * Soundness & Confinement (`NC-12b`):
 *   - Strict JSON-RPC 2.0 validation (`-32700` Parse error, `-32600` Invalid Request,
 *     `-32601` Method not found, `-32602` Invalid params);
 *   - Strict workspace path confinement — every `filePath` escaping `workspaceRoot` (`../`,
 *     absolute outside root, or symlink traversal) is deterministically rejected with
 *     `WORKSPACE_ACCESS_DENIED`.
 */
export interface JsonRpcRequest {
    readonly jsonrpc: '2.0';
    readonly id?: string | number | null;
    readonly method: string;
    readonly params?: Record<string, unknown>;
}
export interface JsonRpcErrorObject {
    readonly code: number;
    readonly message: string;
    readonly data?: unknown;
}
export interface JsonRpcResponse {
    readonly jsonrpc: '2.0';
    readonly id: string | number | null;
    readonly result?: unknown;
    readonly error?: JsonRpcErrorObject;
}
export interface McpToolDefinition {
    readonly name: string;
    readonly description: string;
    readonly inputSchema: Record<string, unknown>;
}
export declare const ENDASH_MCP_TOOLS: readonly McpToolDefinition[];
export declare class EndashMcpServer {
    readonly workspaceRoot: string;
    private readonly _stdlibShowcasesDir;
    constructor(workspaceRoot?: string);
    /**
     * Enforce strict workspace confinement (`NC-12b`):
     * resolves `userPath` relative to `workspaceRoot` and rejects any path escaping `workspaceRoot`!
     */
    resolveConfinedPath(userPath: string): string;
    private _readSourceFromParams;
    handleRawJsonLine(rawJson: string): JsonRpcResponse | null;
    handleRequestObject(reqObj: unknown): JsonRpcResponse | null;
    private _callTool;
}
/**
 * Start the STDIO JSON-RPC 2.0 MCP loop, supporting BOTH newline-delimited JSON-RPC
 * messages (standard MCP STDIO transport) and `Content-Length: N\r\n\r\n` LSP-framed messages!
 */
export declare function startStdioMcpServer(workspaceRoot?: string): EndashMcpServer;
