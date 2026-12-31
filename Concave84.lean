module
public import Thinning84
public import Positive84

@[expose] public section

/-! Coverage probabilities as a function of the number of draws. -/

noncomputable section
namespace PaperB.Draw84

/-- Log-concavity passes from f to g through the recursion for one
additional required name. Cross products allow an initial string of zeros. -/
private theorem logConcave_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (f g : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (hg : ∀ j, 0 ≤ g j)
    (hle : ∀ j, g j ≤ f j) (hzero : g 0 = 0)
    (hrec : ∀ j, g (j + 1) = b * g j + a * f j)
    (hlc : ∀ j, f j * f (j + 1 + 1) ≤ f (j + 1) ^ 2) :
    ∀ j, g j * g (j + 1 + 1) ≤ g (j + 1) ^ 2 := by
  have cross (j : ℕ) : g j * f (j + 1) ≤ g (j + 1) * f j := by
    induction j with
    | zero =>
      rw [hzero, zero_mul]
      exact mul_nonneg (hg _) (hf _)
    | succ j ih =>
      rcases (hf j).eq_or_lt with hj | hj
      · have hgj : g j = 0 := le_antisymm ((hle j).trans hj.ge) (hg j)
        have hnext : g (j + 1) = 0 := by rw [hrec, hgj, ← hj, mul_zero, mul_zero, zero_add]
        rw [hnext, zero_mul]
        exact mul_nonneg (hg _) (hf _)
      · apply le_of_mul_le_mul_left _ hj
        calc
          _ = g (j + 1) * (f j * f (j + 1 + 1)) := by ring
          _ ≤ g (j + 1) * f (j + 1) ^ 2 := mul_le_mul_of_nonneg_left (hlc j) (hg _)
          _ = b * f (j + 1) * (g j * f (j + 1)) + a * f j * f (j + 1) ^ 2 := by
            rw [hrec j]
            ring
          _ ≤ b * f (j + 1) * (g (j + 1) * f j) + a * f j * f (j + 1) ^ 2 :=
            add_le_add_left (mul_le_mul_of_nonneg_left ih (mul_nonneg hb (hf _))) _
          _ = _ := by rw [hrec (j + 1)]; ring
  intro j
  have hid : g (j + 1) ^ 2 - g j * g (j + 1 + 1) =
      a * (g (j + 1) * f j - g j * f (j + 1)) := by
    rw [hrec (j + 1), hrec j]
    ring
  rw [← sub_nonneg, hid]
  exact mul_nonneg ha (sub_nonneg.mpr (cross j))

private lemma cover_succ_le {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : (m + 1 : ℝ) * x ≤ 1)
    (j : ℕ) : cover x j (m + 1) ≤ cover x j m := by
  have hx1 : 0 ≤ 1 - x := by nlinarith [(show (0 : ℝ) ≤ m by positivity)]
  have h := mul_nonneg (pow_nonneg hx1 j) (cover_nonneg hx j m (by nlinarith))
  exact sub_nonneg.mp (h.trans (miss_next hx j m hm))

/-- Adding a draw cannot decrease the probability of hitting all m names. -/
theorem cover_mono {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (hm : m * x ≤ 1) (j : ℕ) :
    cover x j m ≤ cover x (j + 1) m := by
  cases m with
  | zero => simp
  | succ m =>
    push_cast at hm
    rw [cover]
    have h := mul_le_mul_of_nonneg_left (cover_succ_le hx hm j)
      (show 0 ≤ ((m : ℝ) + 1) * x by positivity)
    linarith only [h]

/-- The probability of hitting all m required names is log-concave in time. -/
theorem cover_logConcave {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (hm : m * x ≤ 1) :
    ∀ j, cover x j m * cover x (j + 1 + 1) m ≤ cover x (j + 1) m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hg (j : ℕ) := cover_nonneg hx j (m + 1) hm
    push_cast at hm
    have hm' : (m : ℝ) * x ≤ 1 := by nlinarith
    exact logConcave_step (a := ((m : ℝ) + 1) * x) (by positivity) (sub_nonneg.mpr hm)
      (fun j => cover x j m) (fun j => cover x j (m + 1))
      (fun j => cover_nonneg hx j m hm') hg (cover_succ_le hx hm)
      (by simp [cover]) (fun j => by rw [cover]) (ih hm')

private lemma uniform_mass {k : ℕ} (hk : 0 < k) : (k : ℝ) * (1 / (k : ℝ)) ≤ 1 := by
  field_simp
  exact le_rfl

theorem p_nonneg {k : ℕ} (hk : 0 < k) (j : ℕ) : 0 ≤ p j k :=
  cover_nonneg (by positivity) j k (uniform_mass hk)

theorem p_mono {k : ℕ} (hk : 0 < k) (j : ℕ) : p j k ≤ p (j + 1) k :=
  cover_mono (by positivity) k (uniform_mass hk) j

theorem p_logConcave {k : ℕ} (hk : 0 < k) (j : ℕ) :
    p j k * p (j + 1 + 1) k ≤ p (j + 1) k ^ 2 :=
  cover_logConcave (by positivity) k (uniform_mass hk) j

end PaperB.Draw84
