module
public import Include50Replay

@[expose] public section

/-! When j is at least two the bracket shrinks at least linearly in the set size. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open IncludeI50 SpansI50
namespace ScaleM50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n m h s j : ℕ} {ℓ p a b u t : ℝ}

lemma homogeneous (hj : 1 ≤ j) (ha : 0 < a) (hb : 0 < b) :
    bracket d j a = (a/b)^(j-1)*bracket d j b := by
  have h : 2*exp 1*d*a/j = (a/b)*(2*exp 1*d*b/j) := by field_simp
  have ht : (a/b)^j = (a/b)^(j-1)*(a/b) := by
    rw [← pow_succ,Nat.sub_add_cancel hj]
  rw [bracket,bracket,h,mul_pow,ht]
  field_simp

lemma decay (hj : 2 ≤ j) (hu : 0 < u) (ha : 0 < a) (hs : 0 < s)
    (h : a ≤ u) (hb : bracket d j u ≤ 1/2) :
    bracket d j a ^ s ≤ a/u * (1/2)^s := by
  rw [homogeneous (by omega : 1 ≤ j) ha hu,mul_pow]
  have hn : 0 ≤ a/u := by positivity
  have hp : a/u ≤ 1 := (div_le_one hu).mpr h
  have he := pow_le_of_le_one hn hp (by omega : j-1 ≠ 0)
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by unfold bracket; positivity) hb _) ?_ hn
  · exact (pow_le_of_le_one (by positivity) (he.trans hp) (by omega : s ≠ 0)).trans he
  unfold bracket
  positivity

end ScaleM50
#print axioms ScaleM50.decay
