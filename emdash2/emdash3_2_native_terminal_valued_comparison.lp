/*
  Native nerve construction and laws.
  Audited source: native_terminal_valued_comparison.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_nat_arithmetic;

symbol nerve_terminal_valued_along [A : Cat]
  (F G : τ (Functor A Terminal_cat))
  : τ (@OmegaEquivAlong (Functor_cat A Terminal_cat) F G Terminal_obj)
≔ @omega_equiv_along_intro (Functor_cat A Terminal_cat) F G Terminal_obj
    Terminal_obj Terminal_obj
    (@contractible_path_center Unit_grpd unit_is_contr
      (@comp_fapp0 (Functor_cat A Terminal_cat) F G F Terminal_obj Terminal_obj)
      (@id (Functor_cat A Terminal_cat) F))
    (@contractible_path_center Unit_grpd unit_is_contr
      (@comp_fapp0 (Functor_cat A Terminal_cat) G F G Terminal_obj Terminal_obj)
      (@id (Functor_cat A Terminal_cat) G));

symbol nerve_terminal_valued_path [A : Cat]
  (F G : τ (Functor A Terminal_cat))
  : τ (@= (Functor A Terminal_cat) F G)
≔ @omega_cast_to_object_path (Functor_cat A Terminal_cat) F G
    (@omega_equiv_pack (Functor_cat A Terminal_cat) F G Terminal_obj
      (@nerve_terminal_valued_along A F G));
