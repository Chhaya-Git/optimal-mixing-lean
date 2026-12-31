module
public import Reference107
public import TiltCompare107

@[expose] public section

/-! Count all large cells, including the ones on lines with poor marginals.
A tangent of the squared deviation absorbs the background contribution
to each large cell, leaving a cost in squared Hellinger distance. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1500000
variable {q : ℕ} {x : Fin q → Fin q → ℝ} {a : Cell q} {t v : Cell q → ℝ}

def largeCells (t : Cell q → ℝ) : Finset (Cell q) :=
  univ.filter fun b => 1/40 ≤ ((q:ℝ)-1)*t b

theorem ref_upper (H : Balanced x) (hq : (200:ℝ) ≤ q) (a b : Cell q) :
    ref x a b ≤ (100/99)*cell x b := by
  have hu : 99/100 ≤ avail x a.1 a.2 := by
    rw [allowed H,show 2/(q:ℝ) = 2*(1/q) by ring]
    have hp := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 200) hq
    linarith only [hp,H.nn a.1 a.2]
  have hc := (cell_law H).nn b
  unfold ref
  split
  · apply (div_le_iff₀ (positive H _ _)).mpr
    linarith only [mul_le_mul_of_nonneg_left hu hc]
  · positivity

private theorem cell_charge {q t w u : ℝ} (hq : 200 ≤ q)
    (ht : 0 ≤ t) (hw : 0 ≤ w) (hu : w ≤ 100/99*u)
    (hl : 1/40 ≤ (q-1)*t) :
    1 ≤ 3400*(q*u-1/q)^2 + 1320*(q:ℝ)*(√t-√w)^2 := by
  have hq' : 0 ≤ q := by linarith only [hq]
  have hm : t ≤ 11/10*w + 11*(√t-√w)^2 := by
    linarith only [sq_sqrt ht,sq_sqrt hw,sq_nonneg (10*√t - 11*√w)]
  have hb : q*u ≤ 25*(q*u-1/q)^2 + 3/200 := by
    linarith only [sq_nonneg (q*u-1/q-1/50),
      one_div_le_one_div_of_le (by norm_num : (0:ℝ)<200) hq]
  linarith only [hl, ht, mul_le_mul_of_nonneg_left hm hq',
    mul_le_mul_of_nonneg_left hu hq', hb, sq_nonneg (q*u-1/q)]

theorem large_ref_count (H : Balanced x) (hq : (200:ℝ) ≤ q)
    (a : Cell q) (ht : Law t) :
    ((largeCells t).card:ℝ) ≤ 3400*dev x + 1320*(q:ℝ)*hell t (ref x a) := by
  have hw := ref_law H a
  let f := fun b => 3400*((q:ℝ)*cell x b-1/q)^2 +
    1320*(q:ℝ)*(√(t b)-√(ref x a b))^2
  have hb : ∑ b ∈ largeCells t, (1:ℝ) ≤ ∑ b, f b := by
    refine le_trans (sum_le_sum fun b h => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => by unfold f; positivity)
    exact cell_charge hq (ht.nn b) (hw.nn b) (ref_upper H hq a b) (mem_filter.mp h).2
  have he : ∑ b, ((q:ℝ)*cell x b-1/q)^2 = dev x := by
    rw [Fintype.sum_prod_type]
    rfl
  simp only [f,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←mul_sum,he] at hb
  exact hb

theorem count_large (H : Balanced x) (hq : (200:ℝ) ≤ q) (a : Cell q)
    (hv : Law v) (hs : ∀ b, 0 < v b → 0 < ref x a b) :
    ((largeCells (tilt v (ref x a))).card:ℝ) ≤ 3400*(dev x + q*hell v (ref x a)) := by
  refine (large_ref_count H hq a (tilt_law hv hs)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (tilt_hell_sharp hv (ref_law H a) hs)
    (Nat.cast_nonneg (α:=ℝ) q),mul_nonneg (Nat.cast_nonneg (α:=ℝ) q)
      (hell_nonneg v (ref x a))]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ref_upper
#print axioms PaperB.Overlap107.large_ref_count
#print axioms PaperB.Overlap107.count_large
