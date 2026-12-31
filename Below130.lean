module
public import Main129

@[expose] public section

/-! The ordinary and weighted cell limits force the second moment to be
at least the cycle factor in the limit. This direction needs no control
of a reciprocal density, including at a forbidden cycle length. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Filter
set_option maxHeartbeats 1500000

variable {ι : Type} {l : Filter ι} {W : ι → Type} [∀ n, Fintype (W n)]
  {P X : ∀ n, W n → ℝ} {Y : ∀ n, W n → ℕ → ℕ} {a t : ℕ → ℝ}

theorem finite_below130 (hp : ∀ n w, 0 ≤ P n w)
    (ho : ordinary125 l P Y a) (hw : weighted125 l P X Y a t)
    {k : ℕ} (S : Finset (Fin k → ℕ)) {b : ℝ}
    (hb : b < ∑ x ∈ S, law125 a x * (tilt125 a t x)^2) :
    ∀ᶠ n in l, b < sq125 (P n) (X n) := by
  have he (x : Fin k → ℕ) : law125 a x * (tilt125 a t x)^2 -
      2*(law125 a x * tilt125 a t x)*tilt125 a t x = -(law125 a x * (tilt125 a t x)^2) := by
    ring
  have ht := tendsto_finsetSum S fun x _ =>
    ((ho k x).mul_const ((tilt125 a t x)^2)).sub
      (((hw k x).const_mul 2).mul_const (tilt125 a t x))
  simp only [he,sum_neg_distrib] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (neg_lt_neg hb))] with n hn
  have hpos : 0 ≤ sq125 (P n) (X n) + ∑ i ∈ S,
      (atom125 (P n) (prefix125 Y k n) i * (tilt125 a t i)^2 -
        2 * atom125 (shift125 (P n) (X n)) (prefix125 Y k n) i * tilt125 a t i) := by
    rw [←project125]
    exact sum_nonneg fun w _ => mul_nonneg (hp n w) (sq_nonneg _)
  linarith only [hn,hpos]

theorem below130 (hp : ∀ n w, 0 ≤ P n w)
    (hs : Summable (fun i => a i * (t i)^2))
    (ho : ordinary125 l P Y a) (hw : weighted125 l P X Y a t)
    {b : ℝ} (hb : b < full125 a t) :
    ∀ᶠ n in l, b < sq125 (P n) (X n) := by
  obtain ⟨k,hk⟩ := ((exp_partial125 hs).eventually (lt_mem_nhds hb)).exists
  obtain ⟨m,hm⟩ := ((square_limit125 a t k).eventually (lt_mem_nhds hk)).exists
  exact finite_below130 hp ho hw (box125 k m) hm

end PaperB.Overlap107
#print axioms PaperB.Overlap107.finite_below130
#print axioms PaperB.Overlap107.below130
