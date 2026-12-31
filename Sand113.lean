module
public import Upper112
public import Back112

@[expose] public section

/-! Exponent for every pair of required lines, including light entries.
Here the argument d counts only the draws remaining after one mark. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {b : Cell q}

def weight113 (D : ℕ) (t : Cell q → ℝ) (b : Cell q) :=
  exp ((D:ℝ)*(bothMass111 t b-1))

theorem Scale.power113 (H : Scale (d+1) q ℓ r) (ht : Law t)
    (hi : |((q:ℝ)-1)*lineRow t b.1-1| ≤ tol q)
    (hj : |((q:ℝ)-1)*lineCol t b.2-1| ≤ tol q) :
    (1-fine112 q ℓ)*weight113 (d+1) t b ≤ bothMass111 t b ^ d ∧
    bothMass111 t b ^ d ≤ (1+fine112 q ℓ)*weight113 (d+1) t b := by
  have hq := H.qp
  have hm : 1-bothMass111 t b ≤ 6/(q:ℝ) := by
    rw [bothMass111]
    linarith only [H.good_mass112 hi,H.good_mass112 hj,ht.nn b,show 6/(q:ℝ) = 2*(3/q) by ring]
  have hh : 1/2 ≤ bothMass111 t b := by
    have h : 6/(q:ℝ) ≤ 1/2 := (div_le_iff₀ hq).mpr (by linarith only [H.many])
    linarith only [hm,h]
  have ht' := (both_mass_bounds111 ht b).2
  have hv := power_exp111 hh ht' d
  have hd : (d:ℝ)+1 ≤ ℓ*q := by
    have he := H.eqn
    rw [Nat.cast_succ] at he
    exact he.trans_le (mul_le_mul_of_nonneg_right H.high hq.le)
  have h₁ : 2*((d:ℝ)+1)*(1-bothMass111 t b)^2 ≤ fine112 q ℓ := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
      (pow_le_pow_left₀ (sub_nonneg.mpr ht') hm 2) (sq_nonneg _)
      (by have := H.lp; positivity)).trans ?_
    unfold fine112
    field_simp
    nlinarith only [H.lp]
  have h₂ : 2*(1-bothMass111 t b) ≤ fine112 q ℓ := by
    refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    unfold fine112
    field_simp
    nlinarith only [H.lp]
  unfold weight113
  rw [Nat.cast_succ]
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left h₁ _) (exp_pos _).le).trans hv.1,
    hv.2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl h₂) (exp_pos _).le)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.power113
