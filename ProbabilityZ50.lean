module
public import TestsZ50

@[expose] public section

/-! All active palettes and proper partial colourings satisfy the two-round test outside one exponentially unlikely event. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PaletteQ50 TailQ50 ScatterQ50 WitnessQ50 RangeF50 ScopeH50
namespace ProbabilityZ50
set_option maxHeartbeats 1700000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {G : Network V} {A B : Finset C} {σ : V → C} {i j : C} {d n k q m Q : ℕ}
  {ℓ u b a p g s t : ℝ}
open ActiveZ50 EnsembleY50

lemma union (H : Range n d q ℓ) :
    (2:ℝ)^q * (exp (-(n*ℓ/100))+exp (-(n*ℓ/100))) ≤ exp (-(n*ℓ/200)) := by
  have he : (2:ℝ)^q = exp (q*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  have hp := H.data.hn
  have hq : (q:ℝ) ≤ 2*d := by exact_mod_cast H.upper
  rw [he,← two_mul,← mul_assoc,show (2:ℝ) = exp (log 2) from (exp_log (by norm_num)).symm,
    ← exp_add,← exp_add,exp_le_exp,exp_log (by norm_num : (0:ℝ) < 2)]
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hu,hq,H.data.order,H.data.hl,H.data.high,
    mul_le_mul_of_nonneg_left hu H.hq.le,mul_le_mul_of_nonneg_left H.data.hl hp.le]

theorem probability (H : Range (Fintype.card V) d (Fintype.card C) ℓ)
    (hm : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V => Centred45.residual G d ∧ ¬Active G C ℓ) ≤
      exp (-(Fintype.card V*ℓ/200)) := by
  let q := fun (B : Finset C) (G : Network V) => early B d ℓ G ∨ late B d ℓ G
  refine le_trans (LawM50.mono (A₀:=fun G => ∃ B, q B G) d
    (fun _ hd h => witness H hd h.1 h.2)) ?_
  refine le_trans (UnionH50.union d univ q (fun _ h => by simpa using h)) ?_
  refine le_trans (sum_le_sum fun B _ => (UnionH50.two d
    (Q:=q B) (fun _ h => h)).trans (add_le_add (TestsZ50.early_bound H hm B)
      (TestsZ50.late_bound H hm B))) ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
  exact union H

end ProbabilityZ50
#print axioms ProbabilityZ50.probability
