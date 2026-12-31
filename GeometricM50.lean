module
public import ScaleM50

@[expose] public section

/-! An explicit finite geometric sum controls the union over set sizes. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open IncludeI50 SpansI50
namespace GeometricM50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n m h s j : ℕ} {ℓ p a b u t : ℝ}

lemma series (n : ℕ) :
    ∑ s ∈ Finset.range n, (s:ℝ)*(1/2)^s = 2 - 2*(n+1)*(1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,pow_succ]
    ring

lemma sum (S : Finset ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∑ s ∈ S, (s:ℝ)*a*(1/2)^s) ≤ 2*a := by
  have hs : S ⊆ Finset.range (S.sup id+1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  calc
    _ ≤ ∑ s ∈ Finset.range (S.sup id+1), (s:ℝ)*a*(1/2)^s :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = (∑ s ∈ Finset.range (S.sup id+1), (s:ℝ)*(1/2)^s)*a := by
      rw [sum_mul]
      exact sum_congr rfl (fun _ _ => mul_right_comm _ _ _)
    _ ≤ _ := by
      rw [series]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) ha

end GeometricM50
#print axioms GeometricM50.sum
