module
public import Thinning84
public import Coverage84

@[expose] public section

noncomputable section
namespace PaperB.Draw84
open PaperB.Coverage84

/-- Of t optional draws, the number retained has the binomial law with
retention probability 1−δ. There are also j certain draws. -/
theorem thin_eq_binE (δ : ℝ) (f : ℕ → ℝ) (t j : ℕ) :
    thin δ f t j = binE t (fun i => f (j+i)) (1-δ) := by
  induction t generalizing j with
  | zero => simp [thin, binE_zero]
  | succ t ih =>
    rw [thin, ih, ih, binE_succ]
    have ha (i : ℕ) : j+1+i = j+(i+1) := by omega
    simp_rw [ha]
    ring

/-- A draw retained with probability z and uniform among k names
hits any specified name with probability z/k. -/
theorem binE_p_eq_cover (d k : ℕ) (z : ℝ) :
    binE d (fun j => p j k) z = cover (z / (k:ℝ)) d k := by
  have h := (thin_eq_binE (1-z) (fun i => p i k) d 0).symm.trans
    (thin_cover (1-z) (1 / (k:ℝ)) d k)
  simpa only [zero_add, sub_sub_cancel, mul_one_div] using h

/-- Condition on the next name being absent. Its mass is then
removed from the denominator of the other required probabilities. -/
theorem cover_sub_succ {x : ℝ} (hx : x ≠ 1) (d m : ℕ) :
    cover x d m - cover x d (m+1) = (1-x)^d * cover (x/(1-x)) d m := by
  have hx0 : 1-x ≠ 0 := sub_ne_zero.mpr hx.symm
  induction d generalizing m with
  | zero => simp [cover]
  | succ d ih =>
    cases m with
    | zero =>
      have h := ih 0
      simp only [cover_empty, mul_one] at h ⊢
      rw [cover, cover_empty, pow_succ]
      push_cast
      linear_combination (1-x) * h
    | succ m =>
      calc
        _ = (1-((m:ℝ)+1+1)*x) * (cover x d (m+1) - cover x d (m+1+1))
              + ((m:ℝ)+1)*x * (cover x d m - cover x d (m+1)) := by
          simp only [cover, Nat.cast_add, Nat.cast_one]
          ring
        _ = _ := by
          rw [ih (m+1), ih m, cover, pow_succ]
          field_simp
          ring

end PaperB.Draw84
