/** Current-native oracle source for the three isolated Cartesian stress slices. */
import { execFileSync } from 'node:child_process';
import { resolve } from 'node:path';

export const currentStressNativeSource = (): string => execFileSync(process.execPath, [
    '--max-old-space-size=1024', '--require', 'ts-node/register',
    'emdash2/audits/pi_sigma_section_profile/frontend_requalification/emit_stress_native.cjs', '-'
], { cwd: resolve(__dirname, '..'), encoding: 'utf8', timeout: 120_000,
    maxBuffer: 16 * 1024 * 1024 });
