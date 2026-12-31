module
public import Slack44
public import Loss44

@[expose] public section
/-! The finite iteration for Paper B in the critical window.

The hypotheses left to the local experiment are the independent product,
the bounds on children, the retained labels and the deletion probability.
The two tolerances and the cap lower bound do not need to be supplied.
-/
noncomputable section
open Real Finset
namespace Window44
open scoped Classical
open Rare44 (ind)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1500000

structure Window (q ℓ K r R B a : ℝ) (k : ℕ) (i : Fin 5) : Prop where
  hB : B = 10^8 * exp 400
  hlarge : 10^12 * B ≤ ℓ
  hmin : 10^36 ≤ ℓ
  hsize : 10^10 * (3 * B * K)^2 ≤ ℓ
  hK : 1 ≤ K
  hr : r = exp ℓ / q
  hr0 : 0 < r
  hthr : r ≤ ℓ - 2 * log ℓ + log 2
  hrℓ : r ≤ ℓ
  hwin : q * exp (-r) ≤ K * ℓ
  hR : R = r * (1 + v i / (2 * ℓ * (1 - 100 / ℓ)))
  ha : a = B * exp (-R) * (1 + R)
  hk : (k : ℝ) ≤ 10 * exp ℓ / ℓ^3

variable {q ℓ K r R B a : ℝ} {k : ℕ} {i : Fin 5}

lemma vb (j : Fin 5) : 0 ≤ v j ∧ v j ≤ 4 := by
  fin_cases j <;> simp [v] <;> norm_num

lemma Window.pos (H : Window q ℓ K r R B a k i) : 0 < ℓ := by
  linarith [H.hmin]

lemma Window.hh (H : Window q ℓ K r R B a k i) : 0 < R ∧ 1 + R ≤ 3 * ℓ := by
  obtain ⟨h₁, h₂⟩ := Slack44.R_sub_le H.hB H.hlarge H.hr0 H.hrℓ (vb i).1 (vb i).2 H.hR
  constructor
  · linarith [H.hr0]
  · linarith [(vb i).2, H.hmin, H.hrℓ]

lemma Window.hb (H : Window q ℓ K r R B a k i) :
    z (v i) - 1 / 100000 ≤ capLow q R (100 / ℓ) B 1 a k / ℓ := by
  simpa only [show (10:ℝ)^5 = 100000 by norm_num] using
    Slack44.slack_v i H.hB H.hlarge rfl H.hr H.hr0 H.hthr H.hrℓ H.hR H.hk H.ha

lemma Window.small (H : Window q ℓ K r R B a k i) :
    0 < a ∧ a ≤ tol ∧ 8 * exp ℓ * a^2 * ℓ ≤ 1 := by
  have hBg := Slack44.B_ge H.hB
  have hB : 0 < B := by linarith
  have hK := H.hK
  have hr := H.hh
  have ha : 0 < a := by rw [H.ha]; have := hr.1; positivity
  have hq : 0 < q := (Slack44.q_eq (ℓ:=ℓ) rfl H.hr H.hr0).2
  have hsc := Loss44.cap_slope hq (by linarith [H.hmin]) hB hK
    H.hr H.hr0 H.hrℓ (by linarith [(Slack44.R_sub_le H.hB H.hlarge H.hr0 H.hrℓ
      (vb i).1 (vb i).2 H.hR).1]) hr.2 H.ha H.hwin
  have h1 : 1 ≤ 3 * B * K := by nlinarith
  exact ⟨ha, Loss44.small_cap H.hmin h1 H.hsize (exp_pos ℓ).le le_rfl ha hsc⟩

variable {J C : Type*} [Fintype J] [Fintype C]
  {Ωc : J → Type*} [∀ j, Fintype (Ωc j)] {μ : ∀ j, Ωc j → ℝ}
  {h : ∀ j, Ωc j → C → ℝ}

structure Trials (μ : ∀ j, Ωc j → ℝ) (h : ∀ j, Ωc j → C → ℝ) (ℓ : ℝ) (i : Fin 5) : Prop where
  hμ0 : ∀ j x, 0 ≤ μ j x
  hμ1 : ∀ j, ∑ x, μ j x = 1
  hh0 : ∀ j x c, 0 ≤ h j x c
  hhρ : ∀ j x c, h j x c ≤ 100 / ℓ
  hmass : ∀ j x, ∑ c, h j x c ≤ 1
  hn : (Fintype.card J : ℝ) ≤ exp ℓ
  hs : ∑ c, ∑ j, pm μ h j c ^ 2 ≤ v i * exp ℓ / ℓ

lemma window_cap (H : Window (Fintype.card C) ℓ K r R B a k i)
    (E : Trials μ h ℓ i) :
    CapHyp μ h (100 / ℓ) (exp ℓ) (v i * exp ℓ / ℓ) R B a 1 (exp ℓ) := by
  have hl := H.pos
  have hq : 0 < (Fintype.card C : ℝ) := (Slack44.q_eq (ℓ:=ℓ) rfl H.hr H.hr0).2
  have hρ : 100 / ℓ ≤ 1 / 4 := (div_le_iff₀ hl).mpr (by linarith [H.hmin])
  refine ⟨E.hμ0, E.hμ1, by positivity, hρ, E.hh0, E.hhρ, E.hmass, ?_, E.hs,
    ?_, by linarith [H.hh.1], ?_, ?_, H.small.1, by norm_num, E.hn, exp_pos _⟩
  · rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j : J, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        unfold pm
        rw [Finset.sum_comm]
        calc
          _ ≤ ∑ x, μ j x := by
            apply Finset.sum_le_sum
            intro x _
            rw [← Finset.mul_sum]
            exact mul_le_of_le_one_right (E.hμ0 j x) (E.hmass j x)
          _ = _ := E.hμ1 j
      _ ≤ _ := by simpa using E.hn
  · have h0 : 0 < 1 - 100/ℓ := by linarith
    rw [H.hR, H.hr]
    apply le_of_eq
    field_simp
  · exact (Slack44.hB_auto H.hB H.hlarge H.hr0 H.hrℓ (vb i).1 (vb i).2 H.hR).2.2
  · rw [H.ha]
    exact le_of_eq (mul_assoc _ _ _).symm

variable {V : Type*} [Fintype V] {G : Network V} {L : V → Finset C} {m : ℕ}
  {A : Finset V} {g : V} {Θ : Type*} [Fintype Θ]
  {ν : (∀ j, Ωc j) → Θ → ℝ} {s : (∀ j, Ωc j) × Θ → LState G L}
  {T : (∀ j, Ωc j) × Θ → Finset C} {p : ℝ}

variable (hA : Indep G A) (hAg : A ⊆ G.nb g)
  (hν0 : ∀ ω θ, 0 ≤ ν ω θ) (hν1 : ∀ ω, ∑ θ, ν ω θ = 1)
  (hT : ∀ w i, Xm L m A (s w) g i = if i ∈ T w then Xp h w.1 i else 0)
  (hdel : ∑ w, jointP μ ν w * ind (k < (univ \ T w).card) ≤ p)
include hA hAg hν0 hν1 hT hdel

/-- One step with the numerical conditions discharged by the window assumptions. -/
theorem window_step (j : Fin 4)
    (H : Window (Fintype.card C) ℓ K r R B a k j.castSucc)
    (E : Trials μ h ℓ j.castSucc) (hp : ℓ * p ≤ 1 / 10^6)
    (M : ℕ) (out : (∀ j, Ωc j) × Θ → LState G L → C → ℝ)
    (hnn : ∀ w t i, 0 ≤ out w t i) (hsum : ∀ w t, ∑ i, out w t i = 1)
    (hunif : ∀ w t, M ≤ (act L t g).card → ∀ i,
      out w t i = ind (i ∈ act L t g) / ((act L t g).card : ℝ))
    (hM : (M : ℝ) ≤ 1 / 100 * ℓ) :
    ℓ * ∑ i, (∑ w, jointP μ ν w *
        Draw44.expect (experiment L A m) (fun t => out w t i) (s w)) ^ 2 < v j.succ := by
  have hb := H.hb
  have h0 := Steps44.b_ge_009 j H.pos hb
  obtain ⟨ha, h1, h2⟩ := H.small
  exact Steps44.avg_sq_norm_step hA hAg (window_cap H E) hν0 hν1 hT hdel (le_refl _)
    j M out hnn hsum hunif (δ:=tol) (by norm_num [tol]) (by norm_num [tol]) H.pos hM hb
    (Loss44.factors ha.le h1) (Loss44.errors H.hmin h0 ha (exp_pos _) h2 hp)

/-- At the terminal input bound, a tail for the number of available colours. -/
theorem window_terminal
    (H : Window (Fintype.card C) ℓ K r R B a k 4)
    (E : Trials μ h ℓ 4) :
    ∑ w, jointP μ ν w *
        (experiment L A m).hit (fun t => ((act L t g).card : ℝ) ≤ 30 / 100 * ℓ) (s w) ≤
      exp (-ℓ / 10 ^ 6) + (exp (-((1:ℝ) ^ 2 / (8 * exp ℓ * a ^ 2))) + p) :=
  Steps44.avg_030_terminal hA hAg (window_cap H E) hν0 hν1 hT hdel (le_refl _) H.pos H.hb

end Window44
#print axioms Window44.window_cap
#print axioms Window44.window_step
#print axioms Window44.window_terminal
