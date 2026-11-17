/*
  Native nerve construction and laws.
  Audited source: native_join_comparison_pasting.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_join_walking_endpoint_paths;

symbol native_join_comparison_paste [K : Cat] [A B C X Y Z : τ (Obj K)]
 (H : τ (Hom K A X)) (J : τ (Hom K B Y)) (L : τ (Hom K C Z))
 (f : τ (Hom K B A)) (g : τ (Hom K C B))
 (r : τ (Hom K Y X)) (s : τ (Hom K Z Y))
 (p : τ (@= (Hom K B X) (@comp_fapp0 K B Y X r J) (@comp_fapp0 K B A X H f)))
 (q : τ (@= (Hom K C Y) (@comp_fapp0 K C Z Y s L) (@comp_fapp0 K C B Y J g)))
 : τ (@= (Hom K C X)
    (@comp_fapp0 K C Z X (@comp_fapp0 K Z Y X r s) L)
    (@comp_fapp0 K C A X H (@comp_fapp0 K C B A f g)))
≔ @eq_trans _ _ _ _
    (@native_join_postcompose_comparison K C Y X r _ _ q)
    (@native_join_precompose_comparison K C B X g _ _ p);
