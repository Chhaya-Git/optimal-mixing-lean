module
public import Groups45
public import Cutoff45
public import Mask45

@[expose] public section

/-! # Trials45: the branch trials from the actual child predictions

The branch weight `h` is the draw vector `vec` of the child at its own site, and the skip
indicator is the cutoff `skip` at `lim ℓ`.  The `Trials` bounds and the skip estimate are read
off from `Pass` through `child_expect`, `child_hit`, `vec ≤ output` and the `lim` cutoff. -/

noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Marked44 Root44 Clipped44
open Rare44 (ind)
open Groups45 Cutoff45 Mask45 Window44 Steps44
set_option linter.unusedSectionVars false

namespace Trials45

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} (L : V → Finset C) (ℓ : ℝ)
  {A : Finset V} (Y : ↥A → Finset V) (s : LState G L)

def h (j : ↥A) (x : Child L (lim ℓ) Y s j) (i : C) : ℝ := vec L (lim ℓ) x.1 j.1 i

def sk (j : ↥A) (x : Child L (lim ℓ) Y s j) : Prop := skip L (lim ℓ) x.1 j.1

variable {L ℓ}

lemma vec_nonneg (t : LState G L) (y : V) (i : C) : 0 ≤ vec L (lim ℓ) t y i := by
  unfold vec ind
  split_ifs <;> positivity

lemma vec_le_output (t : LState G L) (y : V) (i : C) :
    vec L (lim ℓ) t y i ≤ output L ℓ t y i := by
  unfold vec
  split_ifs with hs
  · exact nn L ℓ t y i
  · rw [redraw L ℓ t y (not_lt.mp hs)]

lemma vec_le_rho (hl : 0 < ℓ) (t : LState G L) (y : V) (i : C) :
    vec L (lim ℓ) t y i ≤ 100 / ℓ := by
  unfold vec
  split_ifs with hs
  · positivity
  · have hc : 1 / 100 * ℓ ≤ ((act L t y).card : ℝ) := active.mp (not_lt.mp hs)
    have hc0 : 0 < ((act L t y).card : ℝ) := by linarith
    have hi : ind (i ∈ act L t y) ≤ 1 := by unfold ind; split_ifs <;> norm_num
    calc ind (i ∈ act L t y) / ((act L t y).card : ℝ) ≤ 1 / ((act L t y).card : ℝ) :=
          div_le_div_of_nonneg_right hi hc0.le
      _ ≤ 1 / (1 / 100 * ℓ) := one_div_le_one_div_of_le (by positivity) hc
      _ = 100 / ℓ := by field_simp

lemma vec_mass (t : LState G L) (y : V) : ∑ i, vec L (lim ℓ) t y i ≤ 1 := by
  calc ∑ i, vec L (lim ℓ) t y i ≤ ∑ i, output L ℓ t y i :=
        sum_le_sum fun i _ => vec_le_output t y i
    _ = 1 := total L ℓ t y

theorem trials (t : Fin 4) (hl : 0 < ℓ) (hn : (A.card : ℝ) ≤ exp ℓ)
    (hp : ∀ j : ↥A, Pass L ℓ (Y j) s j.1 t) :
    Trials (μ L (lim ℓ) Y s) (h L ℓ Y s) ℓ t.succ ∧
      (∀ j, ∑ x, μ L (lim ℓ) Y s j x * ind (sk L ℓ Y s j x) ≤ exp (-ℓ / 10^6)) := by
  refine ⟨⟨μ_nonneg L (lim ℓ) Y s, μ_sum L (lim ℓ) Y s,
    fun j x c => vec_nonneg x.1 j.1 c, fun j x c => vec_le_rho hl x.1 j.1 c,
    fun j x => vec_mass x.1 j.1, by simpa using hn, ?_⟩, fun j => ?_⟩
  · -- each branch prediction is dominated by the expected output of the child redraw
    have hj (j : ↥A) : ∑ c, pm (μ L (lim ℓ) Y s) (h L ℓ Y s) j c ^ 2 ≤ v t.succ / ℓ := by
      have hlt := (hp j).2
      simp only [child_expect L (lim ℓ) Y s j] at hlt
      rw [le_div_iff₀ hl, mul_comm]
      refine le_trans ?_ hlt.le
      gcongr with c
      · exact sum_nonneg fun x _ => mul_nonneg (μ_nonneg L (lim ℓ) Y s j x) (vec_nonneg _ _ _)
      · unfold pm h
        exact sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (vec_le_output _ _ _) (μ_nonneg L (lim ℓ) Y s j x)
    have hv : 0 ≤ v t.succ / ℓ := div_nonneg (vb _).1 hl.le
    rw [sum_comm]
    calc ∑ j, ∑ c, pm (μ L (lim ℓ) Y s) (h L ℓ Y s) j c ^ 2 ≤ ∑ _j : ↥A, v t.succ / ℓ :=
          sum_le_sum fun j _ => hj j
      _ = (A.card : ℝ) * (v t.succ / ℓ) := by simp
      _ ≤ exp ℓ * (v t.succ / ℓ) := mul_le_mul_of_nonneg_right hn hv
      _ = v t.succ * exp ℓ / ℓ := by ring
  · -- a skipped child has fewer than `ℓ / 100` available colours
    refine le_trans ?_ (hp j).1
    rw [child_hit L (lim ℓ) Y s j]
    refine sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left ?_ (μ_nonneg L (lim ℓ) Y s j x)
    unfold sk skip ind
    split_ifs with h1 h2 <;> try norm_num
    exact h2 (inactive.mp h1).le

end Trials45

#print axioms Trials45.trials
