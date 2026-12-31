module
public import BothDraw111

@[expose] public section

/-! A bound for the change of law in terms of extra ordinary draws.
No bound on the change in coverage from those extra draws is assumed
in the comparison. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {q d : ℕ} {t : Cell q → ℝ} {I J A B : Finset (Fin q)}
variable {ℓ r u : ℝ} {b : Cell q}

theorem success_exp111 {m : ℝ} (hm : m ≤ 1) (d N : ℕ) :
    1-exp ((d:ℝ)*(1-m) - N*(m/2)) ≤ success111 m (d+N) d := by
  unfold success111
  apply sub_le_sub_left
  rw [pow_add,←mul_assoc,←mul_pow,sub_eq_add_neg ((d:ℝ)*(1-m)),exp_add,←mul_neg,exp_nat_mul,exp_nat_mul]
  have h : 2*(1-m/2) ≤ exp (1-m) := by linarith only [add_one_le_exp (1-m)]
  have h₁ : 1-m/2 ≤ exp (-(m/2)) := by linarith only [add_one_le_exp (-(m/2))]
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) h _) (pow_le_pow_left₀ (by linarith) h₁ _)
    (pow_nonneg (by linarith) _) (by positivity)

theorem block_extra111 (ht : Law t) (hz : 0 < blockMass111 t A B)
    (I J : Finset (Fin q)) (d N : ℕ) :
    let m := blockMass111 t A B
    (1-exp ((d:ℝ)*(1-m) - N*(m/2))) * covChance111 (blockLaw111 t A B) d I J ≤
      covChance111 t (d+N) I J := by
  have hh := (block_mass_bounds111 ht A B).2
  have hs := block_law111 ht hz
  have h (a : Cell q) : blockMass111 t A B*blockLaw111 t A B a ≤ t a := by
    unfold blockLaw111
    split
    · exact (mul_div_cancel₀ _ hz.ne').le
    rw [mul_zero]
    exact ht.nn _
  exact (mul_le_mul_of_nonneg_right (success_exp111 hh d N) (cov_nn111 hs _ _ _)).trans
    (cov_extra111 ht hs hz.le hh h I J (d+N) d)

theorem Scale.rem_extra111 (H : Scale (d+1) q ℓ r) (ht : Law t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hb : GoodCell t (tol q) b)
    (I J : Finset (Fin q)) {N : ℕ} (hN : 64*ℓ ≤ N) :
    (1-exp (-10*ℓ)) * remCover111 d I J (mix111 t u) b ≤
      covChance111 (mix111 t u) (d+N) (I.erase b.1) (J.erase b.2) := by
  have hq : (12:ℝ) ≤ q := by linarith only [H.many]
  obtain ⟨hm,_,hh⟩ := both_mass_good111 ht hu hb H.tol_bounds.2.1 hq
  obtain ⟨hem,hes⟩ := block_singleton111 (mix111 t u) b
  have hm' : 0 < blockMass111 (mix111 t u) {b.1} {b.2} := by rw [hem];linarith
  have he := block_extra111 (mix_law111 ht hu) hm' (I.erase b.1) (J.erase b.2) d N
  dsimp only at he
  rw [hem,hes] at he
  refine le_trans (mul_le_mul_of_nonneg_right ?_
    (remCover_nn111 (mix_law111 ht hu) d I J b)) he
  apply sub_le_sub_left
  apply exp_le_exp.mpr
  have hp := H.qp
  have hd : (d:ℝ)*(6/(q:ℝ)) ≤ 6*ℓ := by
    have heq := H.eqn
    rw [Nat.cast_add_one] at heq
    rw [←mul_div_assoc,div_le_iff₀ hp]
    linarith only [heq,mul_le_mul_of_nonneg_right H.high hp.le]
  linarith only [hd,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) N),hN]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.success_exp111
#print axioms PaperB.Overlap107.block_extra111
#print axioms PaperB.Overlap107.Scale.rem_extra111
