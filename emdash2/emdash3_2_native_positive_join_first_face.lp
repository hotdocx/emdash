/*
  Native nerve construction and laws.
  Audited source: native_positive_join_first_face.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_positive_join_first_face_component;
require open emdash.emdash3_2_native_terminal_join_right_core;

symbol native_positive_join_first_face_path (n : τ Nat_grpd)
 : τ (NativePositiveJoinFirstFaceLaw n)
≔ native_positive_join_first_face_from_core native_terminal_join_right_coefficient_beta n;
