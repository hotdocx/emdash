/*
  Native nerve construction and laws.
  Audited source: native_terminal_join_keep_core.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_terminal_join_right_core;
require open emdash.emdash3_2_native_terminal_join_keep_type;

constant symbol native_terminal_join_keep_coefficient_coherence [S P : Cat]
 (j : τ (Functor S P)) : τ (@NativeTerminalJoinKeepCoefficientLaw S P j);
