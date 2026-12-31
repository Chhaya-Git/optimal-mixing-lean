module
public import CycleSumLog116

@[expose] public section

/-! The logarithmic estimates also follow directly from convergence of
the second-moment sum when d ≥ 3. Positivity of every cycle factor then
gives a strictly positive deterministic product with counts replaced by
their means. This does not prove convergence of a random product. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Filter
set_option maxHeartbeats 1500000

theorem cycleMean_one116 {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) : 1 ≤ cycleMean116 d n := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [cycleMean116,le_div_iff₀ (by positivity),one_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith only [hd'] : 2 ≤ (d:ℝ)-1) n)
  clear hn'
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ,pow_succ]
    linarith only [h,ih]

theorem cycle_log_of_sq116 {d q : ℕ} {θ : ℝ} (hd : 3 ≤ d)
    (hs : Summable (fun n : ℕ => cycleMean116 d n * delta116 q θ n ^2)) :
    Summable (fun n : ℕ => cycleMean116 d (n+3) *
      (log (1+delta116 q θ (n+3))-delta116 q θ (n+3))) ∧
    Summable (fun n : ℕ => cycleMean116 d (n+3) * log (1+delta116 q θ (n+3))^2) := by
  apply cycle_log_sum116 (by omega) hs
  filter_upwards [eventually_ge_atTop 1,hs.tendsto_atTop_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with n hn hu
  have ht : delta116 q θ n ^ 2 < 1/4 :=
    (le_mul_of_one_le_left (sq_nonneg _) (cycleMean_one116 hd hn)).trans_lt hu
  rw [abs_le]
  constructor <;> nlinarith only [ht]

theorem cycle_product116 {d q : ℕ} {θ : ℝ} (hd : 3 ≤ d)
    (hs : Summable (fun n : ℕ => cycleMean116 d n * delta116 q θ n ^2))
    (hp : ∀ n : ℕ, 3 ≤ n → 0 < 1+delta116 q θ n) :
    ∃ L : ℝ, 0 < L ∧ HasProd (fun n : ℕ =>
      (1+delta116 q θ (n+3)) ^ cycleMean116 d (n+3) *
      exp (-cycleMean116 d (n+3)*delta116 q θ (n+3))) L := by
  let f (n : ℕ) := cycleMean116 d (n+3) *
    (log (1+delta116 q θ (n+3))-delta116 q θ (n+3))
  have h : Summable f := (cycle_log_of_sq116 hd hs).1
  refine ⟨exp (∑' n, f n),exp_pos _,?_⟩
  have he (n : ℕ) : (1+delta116 q θ (n+3)) ^ cycleMean116 d (n+3) *
      exp (-cycleMean116 d (n+3)*delta116 q θ (n+3)) = exp (f n) := by
    rw [Real.rpow_def_of_pos (hp _ (by omega : 3 ≤ n+3)),←exp_add]
    unfold f
    congr 1
    ring
  simp only [he]
  have hh := h.hasSum
  unfold HasSum at hh
  simpa only [HasProd,Real.exp_sum] using hh.rexp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cycleMean_one116
#print axioms PaperB.Overlap107.cycle_log_of_sq116
#print axioms PaperB.Overlap107.cycle_product116
