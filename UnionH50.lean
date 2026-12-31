module
public import Switch50Replay

@[expose] public section

/-! Union bounds over finite families of graph events and the
generating function for subsets of the vertex set. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 EnsembleY50 AvoidZ50
namespace UnionH50
set_option maxHeartbeats 1700000
variable {V I : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n q m : ℕ} {ℓ p r u t x y W T R K : ℝ}

lemma union {Q : Network V → Prop} (d : ℕ) (S : Finset I) (f : I → Network V → Prop)
    (h : ∀ G, Q G → ∃ i ∈ S, f i G) :
    uniform d Q ≤ ∑ i ∈ S, uniform d (f i) := by
  let D := ensemble V d
  let E := fun i => D.filter (f i)
  have he : D.filter Q ⊆ S.biUnion E := by
    intro G hG
    obtain ⟨hG,hQ⟩ := mem_filter.mp hG
    obtain ⟨i,hi,ht⟩ := h G hQ
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hG,ht⟩⟩
  have hu := (card_le_card he).trans card_biUnion_le
  unfold uniform
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hu

lemma two {Q A B : Network V → Prop} (d : ℕ) (h : ∀ G, Q G → A G ∨ B G) :
    uniform d Q ≤ uniform d A + uniform d B := by
  let D := ensemble V d
  have he : D.filter Q ⊆ D.filter A ∪ D.filter B := by
    intro G hG
    obtain ⟨hG,hQ⟩ := mem_filter.mp hG
    rcases h G hQ with ha|hb
    · exact mem_union_left _ (mem_filter.mpr ⟨hG,ha⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hG,hb⟩)
  unfold uniform
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (card_le_card he).trans (card_union_le _ _)

lemma subsets (V : Type*) [Fintype V] (t : ℝ) :
    (∑ A : Finset V, exp (-t*A.card)) ≤ exp (Fintype.card V*exp (-t)) := by
  have he := sum_pow_mul_eq_add_pow (exp (-t)) 1 (univ : Finset V)
  simp only [powerset_univ,one_pow,mul_one,card_univ] at he
  rw [exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (add_one_le_exp (exp (-t))) (Fintype.card V))
  rw [← he]
  exact (sum_congr rfl fun A _ => by rw [mul_comm,exp_nat_mul]).le

omit [Fintype V] in
lemma extract (A : Finset V) (h : x ≤ (A.card:ℝ)) (hx : 0 ≤ x) :
    ∃ B ⊆ A, x ≤ (B.card:ℝ) ∧ (B.card:ℝ) ≤ x+1 := by
  obtain ⟨B,_,hs,hb⟩ := exists_subsuperset_card_eq (empty_subset A)
    (by simp : (∅ : Finset V).card ≤ ⌈x⌉₊) (Nat.ceil_le.mpr h)
  exact ⟨B,hs,by rw [hb]; exact Nat.le_ceil _,by rw [hb]; exact (Nat.ceil_lt_add_one hx).le⟩

end UnionH50
#print axioms UnionH50.union
#print axioms UnionH50.two
#print axioms UnionH50.subsets
