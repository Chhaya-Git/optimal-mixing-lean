module
public import Cutoff45
public import Mask45
public import Split45

@[expose] public section

/-! A uniform list estimate valid after every possible extra draw gives the
    actual prediction for the entire first experiment. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 Window44 Predict44
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Cutoff45 Mask45

namespace Forecast45

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} (L : V → Finset C) (ℓ : ℝ)

def forecast (A : Finset V) (s : LState G L) (g : V) (i : Fin 5) : Prop :=
  (∀ j : Fin 4, i = j.castSucc → Pass L ℓ A s g j) ∧
  (i = 4 → EndPass L ℓ A s g)

def fresh (A : Finset V) (s : LState G L) (i : C) : ℝ :=
  ∏ y : ↥A, (1 - vec L (lim ℓ) s y.1 i)

variable {L ℓ} {A D : Finset V} {g : V} {s : LState G L}
  {K r R B a : ℝ} {k : ℕ} {i : Fin 5}

lemma supp_avg {Ω : Type*} [Fintype Ω] (ν : Ω → ℝ)
    (hν0 : ∀ t, 0 ≤ ν t) (hν1 : ∑ t, ν t = 1)
    {f : Ω → ℝ} {b : ℝ} (h : ∀ t, 0 < ν t → f t ≤ b) : ∑ t, ν t * f t ≤ b := by
  calc
    _ ≤ ∑ t, ν t * b := by
      apply sum_le_sum
      intro t _
      rcases (hν0 t).eq_or_lt with he | hp
      · simp only [← he, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (h t hp) hp.le
    _ = b := by rw [← sum_mul, hν1, one_mul]

/-- No conditions need to be verified on zero-probability neighbour outputs. -/
theorem conclude (H : Window (Fintype.card C) ℓ K r R B a k i)
    (hI : Indep G (A ∪ D)) (hd : Disjoint A D) (hAg : A ⊆ G.nb g)
    (cert : ∀ t, 0 < (experiment L D (lim ℓ)).P s t →
       Cap (fresh L ℓ A t) (rootSet L (lim ℓ) A t g) a (cut C R ℓ B a k)) :
    forecast L ℓ (A ∪ D) s g i := by
  let b := cut C R ℓ B a k
  let W := (experiment L D (lim ℓ)).P s
  have h0 := (experiment L D (lim ℓ)).nonneg s
  have h1 := (experiment L D (lim ℓ)).stochastic s
  have hA : Indep G A := Split45.indep_mono hI subset_union_left
  have hz (t : LState G L) (ht : 0 < W t) : b ≤ Marked44.Z L (lim ℓ) A t g :=
    (mask_cap L (lim ℓ) (mask L (lim ℓ) A t g) (cert t ht)).1
  constructor
  · intro j he
    subst i
    have hb : z (v j.castSucc) - 1 / 100000 ≤ b / ℓ := H.hb
    have hb0 := Steps44.b_ge_009 j H.pos hb
    constructor
    · rw [Draw44.hit_eq_expect, Split45.split_expect L _ hI hd]
      apply supp_avg _ h0 h1
      intro t ht
      exact marked_001 L _ hA hAg t H.pos.le (hb0.trans (hz t ht))
    · let E := 2 * (exp (-(tol ^ 2 * b / 4)) + exp (-ℓ / 10^6))
      have hE : ℓ * E ≤ 1 / 10000 := by
        have hx := Loss44.tiny H.hmin (y:=-(tol^2*b/4)) (by unfold tol; linarith [H.pos])
        have hy := Loss44.tiny H.hmin (y:= -ℓ/10^6) (by linarith [H.pos])
        unfold E
        linarith
      have hj := avg_sq_le h0 h1 (fun t c =>
        Draw44.expect (experiment L A (lim ℓ)) (fun u => output L ℓ u g c) t)
      simp only [Split45.split_expect L _ hI hd]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hj.trans ?_) H.pos.le)
        (Steps44.ell_rhs_lt_step j H.pos (by norm_num [tol] : tol < 1)
          hb (Loss44.factors H.small.1.le H.small.2.1) hE)
      apply supp_avg _ h0 h1
      intro t ht
      exact uniform_sq hA hAg t (mask L (lim ℓ) A t g) H.pos hb0 (cert t ht)
  · intro he
    subst i
    have hb0 := Steps44.b_ge_0306 H.pos H.hb
    unfold EndPass
    rw [Draw44.hit_eq_expect, Split45.split_expect L _ hI hd]
    apply supp_avg _ h0 h1
    intro t ht
    exact marked_030 L _ hA hAg t H.pos.le (hb0.trans (hz t ht))

lemma stable_lists (hI : Indep G (A ∪ D)) {t : LState G L}
    (ht : 0 < (experiment L D (lim ℓ)).P s t) (y : ↥A) :
    act L t y.1 = act L s y.1 := by
  have hD : Indep G D := Split45.indep_mono hI subset_union_right
  have hoff := (support L _ hD ht).1
  exact act_congr L hI (mem_union_left _ y.2) (fun v hv => hoff v (fun hx => hv (mem_union_right _ hx)))

end Forecast45
#print axioms Forecast45.conclude
#print axioms Forecast45.stable_lists
