module
public import EdgesG50

@[expose] public section

/-! Each fixed size contributes a factor n to the power one minus t. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace FixedG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

open EdgesG50 MarkedG50

def one (n d m t : ℕ) := ((m:ℝ)+1)*(scale m d)^(m+t)/(n:ℝ)^(t-1)

lemma arithmetic (hd : 0 < d) (hn : 0 < n) (ht : 0 < t) (hk : k ≤ m) :
    (n:ℝ)^(k+1)*term n d m k t ≤ one n d m t := by
  have hs : 1 ≤ scale m d := by
    have hu : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    unfold scale
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (by linarith)
  have hh := pow_le_pow_right₀ hs (Nat.add_le_add_right hk t)
  unfold one term
  rw [div_pow,show (n:ℝ)^(k+t) = (n:ℝ)^(k+1)*n^(t-1) by
    rw [← pow_add,show k+1+(t-1)=k+t by omega]]
  have hp : 0 < (n:ℝ) := by positivity
  field_simp
  exact hh

lemma fixed (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V)
    (hf : 4*(m+t) ≤ Fintype.card V*d) (ht : 0 < t) (hk : k ≤ m) :
    (∑ g : V, uniform d (found k t g)) ≤ one (Fintype.card V) d m t := by
  have hu : 4*(k+t) ≤ Fintype.card V*d := by omega
  have hs := sum_le_sum (s:=(univ:Finset V).powersetCard (k+1)) fun A hA =>
    EdgesG50.single (show A.card ≤ m+1 by rw [(mem_powersetCard.mp hA).2]; omega) hd hn hu
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ] at hs
  refine (total V d k t).trans (hs.trans ?_)
  refine le_trans ?_ (arithmetic hd (by omega : 0 < Fintype.card V) ht hk)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow _ _)
    (by unfold term scale; positivity)

end FixedG50
#print axioms FixedG50.fixed
