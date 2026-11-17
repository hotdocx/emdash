/*
  Native nerve construction and laws.
  Audited source: native_simplex_whole_families.lp
  Source lineage: audits/native_nerve_foundations/mvp_extraction/source_map.json
*/
require open emdash.emdash3_2_native_augmented_index_action_laws;

injective symbol native_augmented_nerve_func (C : Cat)
 : τ (Functor (Op_cat SemiDeltaPlus_cat) Cat_cart);

rule @fapp0 _ _ (native_augmented_nerve_func $C) $n ↪ native_augmented_simplex_cat $C $n;

symbol native_augmented_nerve_action [C : Cat] [n p : τ Nat_grpd] (f : τ (FaceCode p n))
 : τ (Functor (native_augmented_simplex_cat C n) (native_augmented_simplex_cat C p))
≔ @fapp1_fapp0 (Op_cat SemiDeltaPlus_cat) Cat_cart (native_augmented_nerve_func C) n p f;

// Defining proof-time observation; generic strict action retains runtime ownership.
constant symbol native_augmented_nerve_action_path [C : Cat] [n p : τ Nat_grpd] (f : τ (FaceCode p n))
 : τ (@= (Functor (native_augmented_simplex_cat C n) (native_augmented_simplex_cat C p))
    (@native_augmented_nerve_action C n p f) (native_augmented_simplex_face_func C p n f));

injective symbol geometric_augmented_nerve_func (C : Cat)
 : τ (Functor (Op_cat SemiDeltaPlus_cat) Cat_cart);

rule @fapp0 _ _ (geometric_augmented_nerve_func $C) $n ↪ geometric_augmented_simplex_cat $C $n;

symbol geometric_augmented_nerve_action [C : Cat] [n p : τ Nat_grpd] (f : τ (FaceCode p n))
 : τ (Functor (geometric_augmented_simplex_cat C n) (geometric_augmented_simplex_cat C p))
≔ @fapp1_fapp0 (Op_cat SemiDeltaPlus_cat) Cat_cart (geometric_augmented_nerve_func C) n p f;

// Defining proof-time observation; generic strict action retains runtime ownership.
constant symbol geometric_augmented_nerve_action_path [C : Cat] [n p : τ Nat_grpd] (f : τ (FaceCode p n))
 : τ (@= (Functor (geometric_augmented_simplex_cat C n) (geometric_augmented_simplex_cat C p))
    (@geometric_augmented_nerve_action C n p f) (geometric_augmented_simplex_face_func C p n f));
