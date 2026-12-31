module
public import Stationary45
public import Slack99

@[expose] public section

/-! Adapted from Window44, Predict44, Price44, Failure44 in the pinned library.
The window hypothesis now uses the mean bound from the finite rate test.
Original proofs with that hypothesis propagated are kept in separate namespaces. -/

/-! The finite iteration for Paper B in the critical window.

The hypotheses left to the local experiment are the independent product,
the bounds on children, the retained labels and the deletion probability.
The two tolerances and the cap lower bound do not need to be supplied.
-/
noncomputable section
open Real Finset
namespace BandWindow99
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
  hthr : (1-1/10^7)*ℓ/2 ≤ q * exp (-r)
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
    Slack99.slack_v i H.hB H.hlarge rfl H.hr H.hr0 H.hthr H.hrℓ H.hR H.hk H.ha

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

export Window44 (Trials)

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

end BandWindow99
#print axioms BandWindow99.window_cap
#print axioms BandWindow99.window_step
#print axioms BandWindow99.window_terminal
end

/-! Predictions after fixing the preliminary experiment. Only the uncontrolled
    neighbours are averaged at this point. -/
noncomputable section
open Real Finset
namespace BandPredict99
open scoped Classical
open Rare44 (ind)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 BandWindow99
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000

variable {ℓ K r R B a : ℝ} {k : ℕ}
  {J C : Type*} [Fintype J] [Fintype C]
  {Ωc : J → Type*}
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
end BandPredict99
#print axioms BandPredict99.predict
#print axioms BandPredict99.terminal
end

/-! Absorb the fluctuation cost of the cap into the remaining deletion budget. -/

noncomputable section
namespace BandPrice99
open Real BandWindow99

variable {q ℓ K r R B a : ℝ} {k : ℕ} {i : Fin 5}

lemma exp_lower (hl : 10^36 ≤ ℓ) : ℓ^10 ≤ exp ℓ := by
  have hlp : 0 < ℓ := by linarith
  have h : ℓ ≤ 11 * exp (ℓ/11) := by linarith [Real.add_one_le_exp (ℓ/11)]
  have h11 := pow_le_pow_left₀ hlp.le h 11
  rw [mul_pow, ← Real.exp_nat_mul, show (11 : ℕ) * (ℓ/11) = ℓ by push_cast; ring] at h11
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 11^11 by norm_num)
  calc
    11^11 * ℓ^10 ≤ ℓ * ℓ^10 :=
      mul_le_mul_of_nonneg_right (by linarith : (11:ℝ)^11 ≤ ℓ) (by positivity)
    _ = ℓ^11 := by ring
    _ ≤ _ := h11

lemma slope_sq (H : Window q ℓ K r R B a k i) :
    16 * (a * exp ℓ)^2 ≤ ℓ^10 := by
  have hl := H.pos
  have ha := H.small.1
  have hB : 0 < B := by linarith [Slack44.B_ge H.hB]
  have hq : 0 < q := (Slack44.q_eq (ℓ:=ℓ) rfl H.hr H.hr0).2
  have h1 : 1 ≤ ℓ := by linarith [H.hmin]
  have hsc := Loss44.cap_slope hq h1 hB H.hK
    H.hr H.hr0 H.hrℓ (by linarith [(Slack44.R_sub_le H.hB H.hlarge H.hr0 H.hrℓ
      (vb i).1 (vb i).2 H.hR).1]) H.hh.2 H.ha H.hwin
  have h2 := pow_le_pow_left₀ (by positivity) hsc 2
  have h3 := mul_le_mul_of_nonneg_right H.hsize (show 0 ≤ ℓ^6 by positivity)
  calc
    _ ≤ ℓ^7 := by linarith only [h2, h3, show 0 < ℓ^7 by positivity]
    _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)

theorem price (H : Window q ℓ K r R B a k i) :
    exp (-((1:ℝ)^2 / (8 * exp ℓ * a^2))) + exp (-(2 * exp ℓ / ℓ^10)) ≤
      exp (-(exp ℓ / ℓ^10)) := by
  have hl := H.pos
  have ha := H.small.1
  have hcap : 2 * exp ℓ / ℓ^10 ≤ (1:ℝ)^2 / (8 * exp ℓ * a^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [slope_sq H]
  have h1 : 1 ≤ exp ℓ / ℓ^10 := (one_le_div (by positivity)).mpr (exp_lower H.hmin)
  have h2 : 2 ≤ exp (exp ℓ / ℓ^10) := by
    linarith only [h1, add_one_le_exp (exp ℓ / ℓ^10)]
  calc
    _ ≤ exp (-(2 * exp ℓ / ℓ^10)) + exp (-(2 * exp ℓ / ℓ^10)) :=
      add_le_add_left (exp_le_exp.mpr (neg_le_neg hcap)) _
    _ = 2 * exp (-(2 * exp ℓ / ℓ^10)) := (two_mul _).symm
    _ ≤ exp (exp ℓ / ℓ^10) * exp (-(2 * exp ℓ / ℓ^10)) :=
      mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end BandPrice99
#print axioms BandPrice99.price
end

/-! The conditional exception bound in the window. It is enough to bound the
    deletion count on the event of few skips, uniformly in the other draws. -/
noncomputable section
open Real Finset
namespace BandFailure99
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 BandWindow99 BandPredict99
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
  refine le_trans ?_ ((add_le_add h1 h2).trans (BandPrice99.price H))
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
  exact BandPredict99.predict hA hAg (hν0 ω) (hν1 ω) (hT ω) (hsize ω hk) hc j H
    M (out ω) (hnn ω) (hsum ω) (hunif ω) hM

/-- Terminal short-list prediction with the same exceptional probability. -/
theorem finish (H : Window (Fintype.card C) ℓ K r R B a k 4) (E : Trials μ h ℓ 4) :
    ∑ ω, prodP μ ω * ind (¬ (∑ θ, ν ω θ * (experiment L A m).hit
      (fun t => ((act L t g).card : ℝ) ≤ 30 / 100 * ℓ) (s ω θ) ≤ exp (-ℓ / 10^6))) ≤
      exp (-(exp ℓ / ℓ^10)) := by
  apply failure H E hskip
  intro ω hk hc
  exact BandPredict99.terminal hA hAg (hν0 ω) (hν1 ω) (hT ω) (hsize ω hk) hc H
end BandFailure99
#print axioms BandFailure99.failure
#print axioms BandFailure99.step
#print axioms BandFailure99.finish
end

