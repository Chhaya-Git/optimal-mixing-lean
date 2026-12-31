module
public import GraphTail115

@[expose] public section

/-! The counting upper bounds on the uniform graph. In particular the
imbalance restriction can be discarded at the scale of the conjectured
limit, without any assumption on the sign of the rate. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] {d q m : ℕ}
open Filter EnsembleY50

theorem gap_mean115 (hq : 3 ≤ q) (hd : q-1 ≤ d) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n : ℕ => exp (-(n:ℝ)*Draw84.rate d q) *
      ((∑ G ∈ ensemble (Fin n) d, (Y115 q G - Z115 q ε G)) /
        (ensemble (Fin n) d).card)) (evenSizes115 d) (nhds 0) := by
  simp_rw [mean_yz115]
  exact graph_outside_limit115 hq hd he

theorem scaled_markov115 (V : Type) [Fintype V] (d q : ℕ) (ε : ℝ)
    {s r : ℝ} (hs : 0 ≤ s) :
    r * EnsembleY50.uniform d (fun G : Network V => r ≤ s * (Y115 q G - Z115 q ε G)) ≤
      s * frozenMass115 V d q (away115 ε) := by
  rw [←mean_yz115,EnsembleY50.uniform,←sum_boole,←mul_div_assoc,←mul_div_assoc,
    mul_sum,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun G _ => ?_) (by positivity)
  split
  · next h => rw [mul_one]; exact h
  rw [mul_zero,yz115]
  positivity

theorem gap_probability115 (hq : 3 ≤ q) (hd : q-1 ≤ d) {ε r : ℝ}
    (he : 0 < ε) (hr : 0 < r) :
    Tendsto (fun n : ℕ => EnsembleY50.uniform d (fun G : Network (Fin n) =>
      r ≤ exp (-(n:ℝ)*Draw84.rate d q)*(Y115 q G - Z115 q ε G)))
      (evenSizes115 d) (nhds 0) := by
  have hh := (graph_outside_limit115 hq hd he).div_const r
  rw [zero_div] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall (fun _ => uniform_nn115 _ _)) (Eventually.of_forall fun n => ?_)
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm]
  exact scaled_markov115 (Fin n) d q ε (exp_pos _).le

theorem negative_exp115 (hq : 3 ≤ q) (hd : q-1 ≤ d) (hs : Draw84.rate d q < 0) :
    ∀ᶠ n in evenSizes115 d,
      (q.factorial:ℝ) * anyFrozen115 d q n ≤ exp ((n:ℝ)*(Draw84.rate d q/2)) := by
  filter_upwards [first_upper115 hq hd (half_pos (neg_pos.mpr hs)),evenSizes115.room d]
    with n hn hm
  have hi : 0 < n := by have := hm.1; omega
  have : Nonempty (Fin n) := ⟨⟨0,hi⟩⟩
  rw [show Draw84.rate d q + -Draw84.rate d q / 2 = Draw84.rate d q / 2 by ring] at hn
  exact (frozen_factorial_mean115 (Fin n) d q).trans hn

theorem no_frozen_limit115 (hq : 3 ≤ q) (h : d < q-1 ∨ Draw84.rate d q < 0) :
    Tendsto (anyFrozen115 d q) (evenSizes115 d) (nhds 0) := by
  rcases lt_or_ge d (q-1) with hd|hd
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [evenSizes115.room d] with n hn
    have hi : 0 < n := by have := hn.1; omega
    have : Nonempty (Fin n) := ⟨⟨0,hi⟩⟩
    exact (no_frozen_uniform115 (Fin n) hd).symm
  exact graph_negative115 hq hd (h.resolve_left hd.not_gt)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.gap_mean115
#print axioms PaperB.Overlap107.scaled_markov115
#print axioms PaperB.Overlap107.gap_probability115
#print axioms PaperB.Overlap107.negative_exp115
#print axioms PaperB.Overlap107.no_frozen_limit115
