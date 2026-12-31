module
public import Predict44
public import Price44
public import Skip44

@[expose] public section

/-! The conditional exception bound in the window. It is enough to bound the
    deletion count on the event of few skips, uniformly in the other draws. -/
noncomputable section
open Real Finset
namespace Failure44
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 Window44 Predict44
open Steps44 (v)
set_option maxHeartbeats 1800000
variable {ℓ K r R B a : ℝ} {k : ℕ} {i : Fin 5}
  {J C : Type*} [Fintype J] [Fintype C]
  {Ωc : J → Type*} [∀ j, Fintype (Ωc j)] {μ : ∀ j, Ωc j → ℝ}
  {h : ∀ j, Ωc j → C → ℝ} {skip : ∀ j, Ωc j → Prop}

theorem failure (H : Window (Fintype.card C) ℓ K r R B a k i)
    (E : Trials μ h ℓ i) (hskip : ∀ j, ∑ x, μ j x * ind (skip j x) ≤ exp (-ℓ / 10^6))
    (P : (∀ j, Ωc j) → Prop)
    (ok : ∀ ω, (∑ j, ind (skip j (ω j))) ≤ exp ℓ / ℓ^3 →
       ¬ capBad h a (cut C R ℓ B a k) k ω → P ω) :
    ∑ ω, prodP μ ω * ind (¬ P ω) ≤ exp (-(exp ℓ / ℓ^10)) := by
  let D := fun ω : (∀ j, Ωc j) => exp ℓ / ℓ^3 < ∑ j, ind (skip j (ω j))
  let F := capBad h a (cut C R ℓ B a k) k
  have h1 : ∑ ω, prodP μ ω * ind (F ω) ≤ exp (-((1:ℝ)^2 / (8 * exp ℓ * a^2))) :=
    (window_cap H E).tail k
  have h2 : ∑ ω, prodP μ ω * ind (D ω) ≤ exp (-(2 * exp ℓ / ℓ^10)) :=
    Skip44.skip_tail H.hmin E.hn E.hμ0 E.hμ1 skip hskip
  refine le_trans ?_ ((add_le_add h1 h2).trans (Price44.price H))
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  rw [← mul_add]
  have nn : 0 ≤ prodP μ ω := prod_nonneg fun j _ => E.hμ0 j _
  apply mul_le_mul_of_nonneg_left _ nn
  by_cases hp : P ω
  · rw [ind_neg (not_not.mpr hp)]
    exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  · have he : F ω ∨ D ω := by
      by_contra hn
      exact hp (ok ω (le_of_not_gt (not_or.mp hn).2) (not_or.mp hn).1)
    rw [ind_pos hp, ← ind_pos he]
    exact ind_or_le _ _

variable {V : Type*} [Fintype V] {G : Network V} {L : V → Finset C} {m : ℕ}
  {A : Finset V} {g : V} {Θ : Type*} [Fintype Θ]
  {ν : (∀ j, Ωc j) → Θ → ℝ} {s : (∀ j, Ωc j) → Θ → LState G L}
  {T : (∀ j, Ωc j) → Θ → Finset C}
  (hA : Indep G A) (hAg : A ⊆ G.nb g)
  (hν0 : ∀ ω θ, 0 ≤ ν ω θ) (hν1 : ∀ ω, ∑ θ, ν ω θ = 1)
  (hT : ∀ ω θ i, Xm L m A (s ω θ) g i = if i ∈ T ω θ then Xp h ω i else 0)
  (hskip : ∀ j, ∑ x, μ j x * ind (skip j x) ≤ exp (-ℓ / 10^6))
  (hsize : ∀ ω, (∑ j, ind (skip j (ω j))) ≤ exp ℓ / ℓ^3 →
     ∀ θ, (univ \ T ω θ).card ≤ k)
include hA hAg hν0 hν1 hT hskip hsize

/-- Simultaneous control of the chance of a skip and squared norm at each
    nonterminal step, outside the stated exceptional set. -/
theorem step (j : Fin 4) (H : Window (Fintype.card C) ℓ K r R B a k j.castSucc)
    (E : Trials μ h ℓ j.castSucc) (M : ℕ)
    (out : (∀ j, Ωc j) → Θ → LState G L → C → ℝ)
    (hnn : ∀ ω θ t i, 0 ≤ out ω θ t i) (hsum : ∀ ω θ t, ∑ i, out ω θ t i = 1)
    (hunif : ∀ ω θ t, M ≤ (act L t g).card → ∀ i,
      out ω θ t i = ind (i ∈ act L t g) / ((act L t g).card : ℝ))
    (hM : (M : ℝ) ≤ 1 / 100 * ℓ) :
    ∑ ω, prodP μ ω * ind (¬ (
      (∑ θ, ν ω θ * (experiment L A m).hit
        (fun t => ((act L t g).card : ℝ) ≤ 1 / 100 * ℓ) (s ω θ) ≤ exp (-ℓ / 10^6)) ∧
      ℓ * ∑ i, (∑ θ, ν ω θ *
        Draw44.expect (experiment L A m) (fun t => out ω θ t i) (s ω θ))^2 < v j.succ)) ≤
      exp (-(exp ℓ / ℓ^10)) := by
  apply failure H E hskip
  intro ω hk hc
  exact Predict44.predict hA hAg (hν0 ω) (hν1 ω) (hT ω) (hsize ω hk) hc j H
    M (out ω) (hnn ω) (hsum ω) (hunif ω) hM

/-- Terminal short-list prediction with the same exceptional probability. -/
theorem finish (H : Window (Fintype.card C) ℓ K r R B a k 4) (E : Trials μ h ℓ 4) :
    ∑ ω, prodP μ ω * ind (¬ (∑ θ, ν ω θ * (experiment L A m).hit
      (fun t => ((act L t g).card : ℝ) ≤ 30 / 100 * ℓ) (s ω θ) ≤ exp (-ℓ / 10^6))) ≤
      exp (-(exp ℓ / ℓ^10)) := by
  apply failure H E hskip
  intro ω hk hc
  exact Predict44.terminal hA hAg (hν0 ω) (hν1 ω) (hT ω) (hsize ω hk) hc H
end Failure44
#print axioms Failure44.failure
#print axioms Failure44.step
#print axioms Failure44.finish
