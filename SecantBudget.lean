module
public import SecantCommon

@[expose] public section

/-!
# Coefficients for a finite restriction schedule

For depth J the discount is w = 1/(1+h). The partial sums of the powers
starting at w are concave. They give an affine interpolation of the entropy
budget plus a nonnegative surplus. The formulas include h = 0.
-/

noncomputable section
namespace Flags.Secant.Budget

def w (h : ℝ) : ℝ := (1+h)⁻¹

def G (h : ℝ) (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, w h ^ (k+1)

def C (J : ℕ) (btot c h : ℝ) : ℝ := (btot + 2*J) / (c * G h J)

variable {J j : ℕ} {btot c h : ℝ}

lemma w_pos (hh : 0 ≤ h) : 0 < w h := by
  exact inv_pos.mpr (by linarith)

lemma w_le (hh : 0 ≤ h) : w h ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith)

lemma ratio (hh : 0 ≤ h) (j : ℕ) : (1+h) * w h ^ (j+1) = w h ^ j := by
  rw [pow_succ, mul_left_comm, w, mul_inv_cancel₀ (by linarith : 1+h ≠ 0), mul_one]

lemma G_zero (h : ℝ) : G h 0 = 0 := by simp [G]

lemma G_succ (h : ℝ) (j : ℕ) : G h (j+1) = G h j + w h ^ (j+1) :=
  Finset.sum_range_succ _ _

lemma G_telescopes (hh : 0 ≤ h) (J : ℕ) : h * G h J = 1 - w h ^ J := by
  induction J with
  | zero => simp [G_zero]
  | succ j ih =>
    rw [G_succ, mul_add, ih]
    linarith only [ratio hh j]

lemma G_last (hh : 0 ≤ h) (J : ℕ) : (J : ℝ) * w h ^ J ≤ G h J := by
  have hb : ∀ k ∈ Finset.range J, w h ^ J ≤ w h ^ (k+1) :=
    fun _ hk => pow_le_pow_of_le_one (w_pos hh).le (w_le hh) (Finset.mem_range.mp hk)
  simpa only [G, Finset.card_range, nsmul_eq_mul] using
    (Finset.range J).card_nsmul_le_sum (fun k => w h ^ (k+1)) (w h ^ J) hb

lemma G_pos (hJ : 0 < J) (hh : 0 ≤ h) : 0 < G h J :=
  lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hJ) (pow_pos (w_pos hh) _)) (G_last hh J)

/-- The average discount over a prefix is at least the overall average. -/
lemma G_prefix (hh : 0 ≤ h) (hj : j ≤ J) : (j : ℝ) * G h J ≤ (J : ℝ) * G h j := by
  induction J, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have hw := pow_le_pow_of_le_one (w_pos hh).le (w_le hh) (Nat.le_succ_of_le hn)
    have hd := (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) j)).trans (G_last hh j)
    rw [G_succ, Nat.cast_succ, mul_add, add_mul, one_mul]
    exact add_le_add ih hd

/-- No division by h is needed. -/
lemma G_lower (hh : 0 ≤ h) (J : ℕ) : (J : ℝ) ≤ (1 + h*J) * G h J := by
  linarith only [G_last hh J, congrArg ((J : ℝ) * ·) (G_telescopes hh J)]

lemma C_nn (hJ : 0 < J) (hb : 0 ≤ btot) (hc : 0 < c) (hh : 0 ≤ h) :
    0 ≤ C J btot c h :=
  div_nonneg (by positivity) (mul_pos hc (G_pos hJ hh)).le

lemma C_eq (hJ : 0 < J) (btot : ℝ) (hc : 0 < c) (hh : 0 ≤ h) :
    c * C J btot c h * G h J = btot + 2*J := by
  rw [mul_comm c, mul_assoc, C, div_mul_cancel₀ _ (mul_pos hc (G_pos hJ hh)).ne']

lemma C_upper (hJ : 0 < J) (hb : 0 ≤ btot) (hc : 0 < c) (hh : 0 ≤ h) :
    C J btot c h ≤ (btot / J + 2)*(1+h*J)/c := by
  have hJ' : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  rw [le_div_iff₀ hc, mul_comm _ c]
  apply le_of_mul_le_mul_right _ (G_pos hJ hh)
  rw [C_eq hJ btot hc hh, mul_assoc]
  have hi := mul_le_mul_of_nonneg_left (G_lower hh J)
    (by positivity : 0 ≤ btot / (J : ℝ) + 2)
  rwa [add_mul, div_mul_cancel₀ _ hJ'.ne'] at hi

/-- The exact initial coefficient is C. At the terminal depth the budget
equals btot, and every intermediate budget dominates linear interpolation. -/
theorem schedule_exact (hJ : 0 < J) (hb : 0 ≤ btot) (hc : 0 < c) (hh : 0 ≤ h) :
    ∃ M L : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧ L 0 = 0 ∧ btot = L J ∧
      (∀ j < J, btot * j / J ≤ L j ∧ M j = (1+h)*M (j+1) ∧
        L (j+1)+2 = L j + c*M (j+1)) ∧ M 0 = C J btot c h := by
  let a := C J btot c h
  have ha : 0 ≤ a := C_nn hJ hb hc hh
  have ht : c * a * G h J = btot + 2*J := C_eq hJ btot hc hh
  refine ⟨fun j => a * w h ^ j, fun j => c * a * G h j - 2*j,
    fun j => mul_nonneg ha (pow_nonneg (w_pos hh).le j), ?_, ?_, ?_, ?_⟩
  · simp [G_zero]
  · simp [ht]
  · intro j hj
    refine ⟨?_, ?_, ?_⟩
    · rw [div_le_iff₀ (Nat.cast_pos.mpr hJ : 0 < (J : ℝ))]
      have hx := mul_le_mul_of_nonneg_left (G_prefix hh hj.le) (mul_nonneg hc.le ha)
      linarith only [hx, congrArg ((j : ℝ) * ·) ht]
    · rw [mul_left_comm (1+h), ratio hh j]
    · simp only [G_succ, Nat.cast_succ]
      ring
  · simp [a]

theorem schedule (hJ : 0 < J) (hb : 0 ≤ btot) (hc : 0 < c) (hh : 0 ≤ h) :
    ∃ M L : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧ L 0 = 0 ∧ btot ≤ L J ∧
      (∀ j < J, btot * j / J ≤ L j ∧ M j = (1+h)*M (j+1) ∧
        L (j+1)+2 = L j + c*M (j+1)) ∧ M 0 ≤ (btot / J + 2)*(1+h*J)/c := by
  obtain ⟨M,L,hM,hL,hend,hstep,hstart⟩ := schedule_exact hJ hb hc hh
  exact ⟨M,L,hM,hL,hend.le,hstep,hstart.le.trans (C_upper hJ hb hc hh)⟩

#print axioms schedule_exact
#print axioms schedule
end Flags.Secant.Budget
