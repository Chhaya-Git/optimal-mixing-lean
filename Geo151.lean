module
public import Sharper151

@[expose] public section

/-! Geometric summation of the spread when the Hamming expansion rate is positive. -/
noncomputable section
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1200000

theorem geo_sum151 {n b : ℝ} (hn : 0 < n) (hb : 0 < b) (k : ℕ) :
    (∑ i ∈ range k, ((1+b/n)^i)^2) ≤ n/(2*b) * (((1+b/n)^k)^2-1) := by
  let r := 1+b/n
  have hstep : 1 ≤ n/(2*b) * (r^2-1) := by
    unfold r
    field_simp
    nlinarith only [sq_nonneg b]
  change (∑ i ∈ range k, (r^i)^2) ≤ n/(2*b) * ((r^k)^2-1)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ r k,mul_pow]
    linarith only [ih,mul_le_mul_of_nonneg_right hstep (sq_nonneg (r^k))]

theorem geo151 {V C : Type} [Fintype V] [Fintype C] {G : Network V}
    (hn : 0 < Fintype.card V) {b : ℝ} (hb : 0 < b) {f : G.State C → ℝ}
    (hf : ∀ i : ℕ, lip139 ((1+b/Fintype.card V)^i) (G.heat^[i] f))
    (k : ℕ) (x : G.State C) :
    G.heat^[k] (fun y => f y ^ 2) x - (G.heat^[k] f x)^2 ≤
      (Fintype.card V:ℝ)/(2*b) * ((1+b/Fintype.card V)^k)^2 := by
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr hn
  have hh (i : ℕ) : 0 ≤ (1+b/Fintype.card V)^i := by positivity
  exact ((spread_sum151 hn _ hh hf k x).trans (geo_sum151 hp hb k)).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.geo_sum151
#print axioms PaperB.Overlap107.geo151
