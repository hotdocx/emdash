/* Test-only views of an already supplied displayed map. Their one
   comparison isolates propagation through the whole section constructor. */
require open emdash.emdash3_2;

symbol probe_section_map_left [K : Cat] [E D : τ (Catd K)]
 (FF : τ (@Functord K E D)) : τ (@Functord K E D);
symbol probe_section_map_right [K : Cat] [E D : τ (Catd K)]
 (FF : τ (@Functord K E D)) : τ (@Functord K E D);
unif_rule @probe_section_map_left $K $E $D $FF
  ≡ @probe_section_map_right $K0 $E0 $D0 $GG
  ↪ [ $K0 ≡ $K; $E0 ≡ $E; $D0 ≡ $D; $GG ≡ $FF ];

assert [K : Cat] (E D : τ (Catd K)) (FF : τ (@Functord K E D)) ⊢
 @eq_refl (@Functord K E D) (@probe_section_map_left K E D FF)
 : τ (@= (@Functord K E D)
   (@probe_section_map_left K E D FF) (@probe_section_map_right K E D FF));

assert [K : Cat] (E D : τ (Catd K)) (FF : τ (@Functord K E D))
 (s : τ (Obj (@Pi_cat K E))) ⊢
 @eq_refl (Obj (@Pi_cat K D))
   (@section_postcomp_sec K E D (@probe_section_map_left K E D FF) s)
 : τ (@= (Obj (@Pi_cat K D))
   (@section_postcomp_sec K E D (@probe_section_map_left K E D FF) s)
   (@section_postcomp_sec K E D (@probe_section_map_right K E D FF) s));

assertnot [K : Cat] (E D : τ (Catd K)) (FF GG : τ (@Functord K E D))
 (s : τ (Obj (@Pi_cat K E))) ⊢
 @eq_refl (Obj (@Pi_cat K D))
   (@section_postcomp_sec K E D (@probe_section_map_left K E D FF) s)
 : τ (@= (Obj (@Pi_cat K D))
   (@section_postcomp_sec K E D (@probe_section_map_left K E D FF) s)
   (@section_postcomp_sec K E D (@probe_section_map_right K E D GG) s));

assertnot [K : Cat] (E D : τ (Catd K)) (FF : τ (@Functord K E D))
 (s t : τ (Obj (@Pi_cat K E))) ⊢
 @eq_refl (Obj (@Pi_cat K D))
   (@section_postcomp_sec K E D (@probe_section_map_left K E D FF) s)
 : τ (@= (Obj (@Pi_cat K D))
   (@section_postcomp_sec K E D (@probe_section_map_left K E D FF) s)
   (@section_postcomp_sec K E D (@probe_section_map_right K E D FF) t));
