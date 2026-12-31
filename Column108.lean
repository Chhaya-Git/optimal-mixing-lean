module
public import Rows108
public import Height108
public import Negligible108

@[expose] public section

/-! What remains of the missing-column estimate after the unconditional
row bounds. Its distance term may use up to half the degree. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ}

def columnCost (x : Fin q → Fin q → ℝ) (r : ℝ) :=
  exp (-r) * (99/100*missing x + 45/100*clipped x r)

def Columns (d q : ℕ) (r : ℝ) : Prop :=
  ∀ {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ},
    Profile x P → Aligned x → MassBound x →
    hbar x P ≤ 100 * (defects x + 1) / (q:ℝ)^2 →
    (∑ a, cell x a * log (pairHit x P a / Draw84.p d (q-1))) ≤
      -columnCost x r + (d:ℝ)/2*hbar x P + q*exp (-((d:ℝ)^(1/4:ℝ)))

theorem pay108 (B : Balanced x) (H : Scale d q ℓ r) (hr : 99/100*ℓ ≤ r)
    (hm : 44/100 * ℓ ≤ q*exp (-r)) (ha : Aligned x) (hx : MassBound x) :
    1/(q:ℝ) * (∑ i, (entropy (R x i) - r/2 * (1 - ∑ j, (R x i j)^2))) ≤
      columnCost x r + exp (-(12/100)*ℓ^2) := by
  have hp := H.qp
  have hℓ : 0 ≤ ℓ := by linarith only [H.big]
  have hT := clip_nn B (show 0 ≤ r by linarith only [H.low])
  have hm₁ : 41/100*ℓ ≤ q*exp (-r)*(99/100) := by linarith only [hm,hℓ]
  have hm₂ : 15/100*ℓ ≤ q*exp (-r)*(45/100) := by linarith only [hm,hℓ]
  have hb : 0 ≤ missing x := Nat.cast_nonneg _
  rw [one_div,inv_mul_le_iff₀ hp]
  unfold columnCost
  linarith only [rows108 B H hr ha hx,mul_le_mul_of_nonneg_right hm₁ hb,
    mul_le_mul_of_nonneg_right hm₂ hT]

theorem Profile.no_competitor (D : Profile x P) (H : Scale d q ℓ r)
    (he : ℓ = log (d:ℝ)) (hb : |r - (ℓ - 2*log ℓ + log 2)| ≤ 1/10)
    (hs : exp (-(ℓ^2)/10) ≤ Draw84.rate d q)
    (ha : Aligned x) (hx : MassBound x) (hcol : Columns d q r) :
    phi x P < 2 * Draw84.rate d q := by
  by_contra! hc
  have hr := band_lower108 H.big hb
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr D.len
  have hm := (band_mass108 (q:=(q:ℝ)) H.big (by rw [he,exp_log hp,H.eqn]) hb).1
  have hh := D.hbar108 H hr ha ((exp_pos _).le.trans hs) hc
  have ht := hcol D ha hx hh
  linarith only [hc,hs,ht,D.exact_rate H.eqn,pay108 D.bal H hr hm ha hx,H.negligible he]

theorem Profile.must_be_flat (D : Profile x P) (H : Scale d q ℓ r)
    (he : ℓ = log (d:ℝ)) (hb : |r - (ℓ - 2*log ℓ + log 2)| ≤ 1/10)
    (hs : exp (-(ℓ^2)/10) ≤ Draw84.rate d q) (hc : 2*Draw84.rate d q ≤ phi x P)
    (hk : Covers d q) (hcol : Columns d q r) : dev x = 0 := by
  apply le_antisymm _ (dev_nn x)
  by_contra! h
  obtain ⟨σ,P',D',ha,hp⟩ := D.align
  have hx := D'.close108 H ha ((exp_pos _).le.trans hs) (by rw [hp];exact hc)
    (hk D' ha) (by rw [dev_permute];exact h)
  exact (D'.no_competitor H he hb hs ha hx hcol).not_ge (hp.symm ▸ hc)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pay108
#print axioms PaperB.Overlap107.Profile.no_competitor
#print axioms PaperB.Overlap107.Profile.must_be_flat

