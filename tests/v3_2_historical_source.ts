/** Byte-verified source for frozen, non-promoting acquisition fixtures. */
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { resolve } from 'node:path';

const baseline = 'f8af1fca472657ff1598c639eb29c0566e7b2ec0';
const sources = new Map<string, string>();
export function readFrozenFoundationsSource(path: string, expectedHash: string): string {
    let source = sources.get(path);
    if (source === undefined) {
        source = execFileSync('git', ['show', `${baseline}:${path}`], {
            cwd: resolve(__dirname, '..'), encoding: 'utf8', timeout: 5_000,
            maxBuffer: 8 * 1024 * 1024
        });
        sources.set(path, source);
    }
    const actual = 'sha256:' + createHash('sha256').update(source).digest('hex');
    if (actual !== expectedHash) throw new Error(`Historical source pin mismatch for ${path}: ${actual}`);
    return source;
}
