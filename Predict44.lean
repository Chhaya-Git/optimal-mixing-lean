module
public import Window44

@[expose] public section

/-! Predictions after fixing the preliminary experiment. Only the uncontrolled
    neighbours are averaged at this point. -/
noncomputable section
open Real Finset
namespace Predict44
open scoped Classical
open Rare44 (ind)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 Window44
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000

variable {ℓ K r R B a : ℝ} {k : ℕ}
  {J C : Type*} [Fintype J] [Fintype C]
  {Ωc : J → Type*} [∀ j, Fintype (Ωc j)]
  {h : ∀ j, Ωc j → C → ℝ}
  {V : Type*} [Fintype V] {G : Network V} {L : V → Finset C} {m : ℕ}
  {A : Finset V} {g : V} {Θ : Type*} [Fintype Θ]
  {ν : Θ → ℝ} {s : Θ → LState G L} {T : Θ → Finset C} {ω : ∀ j, Ωc j}

def cut (C : Type*) [Fintype C] (R ℓ B a : ℝ) (k : ℕ) : ℝ :=
  capLow (Fintype.card C) R (100 / ℓ) B 1 a k

lemma average_le {f : Θ → ℝ} {b : ℝ} (hν0 : ∀ t, 0 ≤ ν t)
    (hν1 : ∑ t, ν t = 1) (hf : ∀ t, f t ≤ b) : ∑ t, ν t * f t ≤ b := by
  calc
    _ ≤ ∑ t, ν t * b := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hf t) (hν0 t)
    _ = b := by rw [← sum_mul, hν1, one_mul]

variable (hA : Indep G A) (hAg : A ⊆ G.nb g)
  (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1)
  (hT : ∀ θ i, Xm L m A (s θ) g i = if i ∈ T θ then Xp h ω i else 0)
  (hsize : ∀ θ, (univ \ T θ).card ≤ k)
  (hgood : ¬ capBad h a (cut C R ℓ B a k) k ω)
include hA hAg hν0 hν1 hT hsize hgood

theorem predict (j : Fin 4) (H : Window (Fintype.card C) ℓ K r R B a k j.castSucc)
    (M : ℕ) (out : Θ → LState G L → C → ℝ)
    (hnn : ∀ θ t i, 0 ≤ out θ t i) (hsum : ∀ θ t, ∑ i, out θ t i = 1)
    (hunif : ∀ θ t, M ≤ (act L t g).card → ∀ i,
      out θ t i = ind (i ∈ act L t g) / ((act L t g).card : ℝ))
    (hM : (M : ℝ) ≤ 1 / 100 * ℓ) :
    (∑ θ, ν θ * (experiment L A m).hit
      (fun t => ((act L t g).card : ℝ) ≤ 1 / 100 * ℓ) (s θ) ≤ exp (-ℓ / 10^6)) ∧
    ℓ * ∑ i, (∑ θ, ν θ * Draw44.expect (experiment L A m) (fun t => out θ t i) (s θ))^2
      < v j.succ := by
  let b := cut C R ℓ B a k
  have hb : z (v j.castSucc) - 1 / 100000 ≤ b / ℓ := H.hb
  have hb0 := Steps44.b_ge_009 j H.pos hb
  have hc (t : Θ) : Cap (Xp h ω) (T t) a b := by
    by_contra bad
    exact hgood ⟨T t, subset_univ _, hsize t, bad⟩
  constructor
  · apply average_le hν0 hν1
    intro θ
    exact marked_001 L m hA hAg (s θ) H.pos.le (hb0.trans (mask_cap L m (hT θ) (hc θ)).1)
  · let E := 2 * (exp (-(tol ^ 2 * b / 4)) + exp (-ℓ / 10^6))
    obtain ⟨ha, h1, h2⟩ := H.small
    have hE : ℓ * E ≤ 1 / 10000 := by
      have hx := Loss44.tiny H.hmin (y:=-(tol^2*b/4)) (by unfold tol; linarith)
      have hy := Loss44.tiny H.hmin (y:= -ℓ/10^6) (by linarith [H.pos])
      unfold E
      linarith
    have hj := avg_sq_le hν0 hν1 (fun θ i =>
      Draw44.expect (experiment L A m) (fun t => out θ t i) (s θ))
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hj.trans ?_) H.pos.le)
      (Steps44.ell_rhs_lt_step j H.pos (by norm_num [tol] : tol < 1)
        hb (Loss44.factors ha.le h1) hE)
    apply average_le hν0 hν1
    intro θ
    exact good_sq hA hAg (s θ) M (out θ) (hnn θ) (hsum θ) (hunif θ)
      (hT θ) (by norm_num [tol] : 0 ≤ tol) (by norm_num [tol]) H.pos hM hb0 (hc θ)

theorem terminal (H : Window (Fintype.card C) ℓ K r R B a k 4) :
    ∑ θ, ν θ * (experiment L A m).hit (fun t =>
      ((act L t g).card : ℝ) ≤ 30 / 100 * ℓ) (s θ) ≤ exp (-ℓ / 10^6) := by
  apply average_le hν0 hν1
  intro θ
  have hc : Cap (Xp h ω) (T θ) a (cut C R ℓ B a k) := by
    by_contra bad
    exact hgood ⟨T θ, subset_univ _, hsize θ, bad⟩
  have hb := Steps44.b_ge_0306 H.pos H.hb
  exact marked_030 L m hA hAg (s θ) H.pos.le (hb.trans (mask_cap L m (hT θ) hc).1)
end Predict44
#print axioms Predict44.predict
#print axioms Predict44.terminal
