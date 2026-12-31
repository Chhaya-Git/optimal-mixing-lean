module
public import Failure44

@[expose] public section

/-! A site redraws at the ceiling of the real cutoff. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 Window44 Predict44
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Cutoff45
def lim (ℓ : ℝ) : ℕ := ⌈1 / 100 * ℓ⌉₊

theorem active {n : ℕ} {ℓ : ℝ} : lim ℓ ≤ n ↔ 1 / 100 * ℓ ≤ (n : ℝ) :=
  Nat.ceil_le

theorem inactive {n : ℕ} {ℓ : ℝ} : n < lim ℓ ↔ (n : ℝ) < 1 / 100 * ℓ := by
  simp only [← not_le, active]

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  (L : V → Finset C) (ℓ : ℝ)

def output (s : LState G L) (y : V) : C → ℝ :=
  (Draw44.unif (eff L (lim ℓ) s y) (Draw44.eff_nonempty L (lim ℓ) s y)).p

lemma nn (s : LState G L) (y : V) (c : C) : 0 ≤ output L ℓ s y c :=
  (Draw44.unif _ (Draw44.eff_nonempty L (lim ℓ) s y)).pos c

lemma total (s : LState G L) (y : V) : ∑ c, output L ℓ s y c = 1 :=
  (Draw44.unif _ (Draw44.eff_nonempty L (lim ℓ) s y)).total

lemma redraw (s : LState G L) (y : V) (hy : lim ℓ ≤ (act L s y).card) (c : C) :
    output L ℓ s y c = ind (c ∈ act L s y) / ((act L s y).card : ℝ) := by
  unfold output
  rw [Draw44.unif_p, eff_of_not_skip L (lim ℓ) (show ¬skip L (lim ℓ) s y from not_lt.mpr hy)]
  simp only [ind]
  split_ifs <;> simp

def Pass (A : Finset V) (s : LState G L) (g : V) (j : Fin 4) : Prop :=
  (experiment L A (lim ℓ)).hit (fun t => ((act L t g).card : ℝ) ≤ 1 / 100 * ℓ) s ≤
    exp (-ℓ / 10^6) ∧
  ℓ * ∑ i, Draw44.expect (experiment L A (lim ℓ)) (fun t => output L ℓ t g i) s ^ 2 <
    v j.succ

def EndPass (A : Finset V) (s : LState G L) (g : V) : Prop :=
  (experiment L A (lim ℓ)).hit (fun t => ((act L t g).card : ℝ) ≤ 30 / 100 * ℓ) s ≤
    exp (-ℓ / 10^6)

variable {L ℓ} {A : Finset V} {g : V}

lemma uniform_sq (hA : Indep G A) (hAg : A ⊆ G.nb g)
    (s : LState G L) {T : Finset C} {X : C → ℝ}
    (hT : ∀ i, Xm L (lim ℓ) A s g i = if i ∈ T then X i else 0)
    {a b : ℝ} (hl : 0 < ℓ) (hbℓ : 9 / 100 * ℓ ≤ b) (hc : Cap X T a b) :
    ∑ i, Draw44.expect (experiment L A (lim ℓ)) (fun t => output L ℓ t g i) s ^ 2 ≤
      (1 + a) ^ 2 / (4 * b * (1 - tol) ^ 2) + 2 * (exp (-(tol ^ 2 * b / 4)) + exp (-ℓ / 10 ^ 6)) := by
  obtain ⟨hbZ, hs⟩ := mask_cap L (lim ℓ) hT hc
  have hb : 0 < b := by linarith
  have hZ := hb.trans_le hbZ
  refine (root_sq_norm_tail L (lim ℓ) hA hAg s (lim ℓ) (fun t => output L ℓ t g)
    (fun t => nn L ℓ t g) (fun t => total L ℓ t g) (fun t => redraw L ℓ t g)
    (by norm_num [tol] : 0 ≤ tol) (by norm_num [tol]) hZ hb hs).trans ?_
  have h1 := hit_mono (experiment L A (lim ℓ))
    (E := fun t => (act L t g).card < lim ℓ)
    (F := fun t => ((act L t g).card : ℝ) ≤ 1 / 100 * ℓ)
    (fun _ ht => (inactive.mp ht).le) s
  have h2 := marked_001 L (lim ℓ) hA hAg s hl.le (hbℓ.trans hbZ)
  have h3 : exp (-(tol ^ 2 * Marked44.Z L (lim ℓ) A s g / 4)) ≤ exp (-(tol ^ 2 * b / 4)) :=
    exp_le_exp.mpr (by nlinarith [sq_nonneg tol])
  linarith
