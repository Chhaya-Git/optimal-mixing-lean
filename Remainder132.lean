module
public import Window132

@[expose] public section

/-! Uniform summation of cellwise errors and the residual factorial
correction. No nonemptiness assumption is needed on the set of cells. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset Filter
set_option maxHeartbeats 1500000

theorem remainder132 {d : ℕ} (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n*d = 2*m → |rem120 m - rem120 (2*m)| < η := by
  filter_upwards [uniform_rem132 (show (0:ℝ) < 1/2 by norm_num) (half_pos hη)] with n hn
  intro m hm
  have hh : n ≤ 2*m := hm ▸ Nat.le_mul_of_pos_right n hd
  have hm' : (1:ℝ)/2*n ≤ m := by
    have h' : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hh
    linarith
  have h2 : (1:ℝ)/2*n ≤ ((2*m:ℕ):ℝ) :=
    hm'.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨h1,h2⟩ := abs_lt.mp (hn (2*m) h2)
  obtain ⟨h3,h4⟩ := abs_lt.mp (hn m hm')
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem sum_error132 {B : Type} [Fintype B] {d : ℕ} (hd : 0 < d)
    (x y : ℕ → ℕ → ℝ) (good : ℕ → ℕ → Prop)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ j, good n j → |x n j - y n j| < η)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (k : B → ℕ), n*d = 2*m → (∀ b, good n (k b)) →
      |((∑ b, x n (k b)) - Real.log 2/2 + rem120 m - rem120 (2*m)) -
        ((∑ b, y n (k b)) - Real.log 2/2)| < η := by
  let δ := η/2 / ((Fintype.card B:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hcost : (Fintype.card B:ℝ)*δ ≤ η/2 := by
    have he : δ * ((Fintype.card B:ℝ)+1) = η/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [remainder132 hd (half_pos hη),h δ hδ] with n hr hs
  intro m k hm hk
  have hsum : |(∑ b, x n (k b)) - ∑ b, y n (k b)| ≤ η/2 := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun b _ => (hs (k b) (hk b)).le)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact hcost
  obtain ⟨h1,h2⟩ := abs_le.mp hsum
  obtain ⟨h3,h4⟩ := abs_lt.mp (hr m hm)
  exact abs_lt.mpr ⟨by linarith only [h1,h3],by linarith only [h2,h4]⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.remainder132
#print axioms PaperB.Overlap107.sum_error132
