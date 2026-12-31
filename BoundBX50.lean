module
public import PartsBX50

@[expose] public section

/-! The integer grid estimate with no restriction on large entries. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 NetBS50 SpikesBV50 BudgetBV50 TallBU50 SlotsBF50 EnsembleY50 RangeF50
namespace BoundBX50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open SplitBX50

lemma cost {a b c e f s h v n d : ℝ}
    (ha : |a| ≤ 4992*d*n)
    (hb : |b| ≤ 348/100*d*h)
    (hc : |c| ≤ d/5000*s)
    (he : 2*|e| ≤ d*(66/100*v + 5/3*(s-h) + 7*n))
    (hf : 2*|f| ≤ d/100*s)
    (hd : 0 ≤ d) (hn : 0 ≤ n) (hh : h ≤ s) (hv : v ≤ 1024*n)
    (hs : s ≤ 1024*n) : |a+b-c+2*e+2*f| ≤ 9472*d*n := by
  have ht := mul_le_mul_of_nonneg_left hh hd
  have hv' := mul_le_mul_of_nonneg_left hv hd
  have hs' := mul_le_mul_of_nonneg_left hs hd
  have hp := mul_nonneg hd hn
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul] at he hf
  have he' := abs_le.mp he
  have hf' := abs_le.mp hf
  exact abs_le.mpr ⟨by linarith,by linarith⟩

structure Event (d : ℕ) (ℓ : ℝ) (G : Network V) : Prop where
  weighted : CodeBP50.event d ℓ G
  net : NetBS50.event d ℓ G
  cut : ImbalanceBT50.cuts d ℓ G
  clipped : PulsesBV50.event d ℓ G

theorem test (H : Range (Fintype.card V) d q ℓ) (hr : ∀ x, (G.nb x).card=d)
    (E : Event d ℓ G) : RoundBS50.test G d := by
  intro u hi he
  have hl : 1 ≤ ℓ := by linarith [H.data.hl]
  have he' := (norm_light ℓ u).trans he
  have ha := E.net (light ℓ u) (fun i => by unfold light;split;exact hi _;exact NetBS50.zero)
    (light_entry _ _) he'
  have hb := HighBU50.high H.data (tall he ℓ) E.weighted E.cut hr
  have hc := HighBU50.overlap H.data (tall he' ℓ) E.weighted (middle_entry ℓ u)
  have hm : energy (mid ℓ u) ≤ energy u := by
    unfold mid
    linarith only [norm_high ℓ (light ℓ u),PolarBS50.nonnegative (low ℓ (light ℓ u)),norm_light ℓ u]
  have ht := CrossBW50.small H E.weighted E.clipped (spike hi he d ℓ) hr
    (low_entry ℓ u) (PartsBX50.disjoint hl u d)
  have hf := ExtremeBW50.bound H hr (giant_entry ℓ d u) (low_entry ℓ u)
  have hh : energy (high ℓ u) ≤ energy u := by
    linarith only [norm_high ℓ u,PolarBS50.nonnegative (low ℓ u)]
  rw [show energy (low ℓ u)=energy u-energy (high ℓ u) by linarith only [norm_high ℓ u]] at ht
  rw [PartsBX50.identity hl _ _ _ d]
  exact cost ha hb (hc.trans (mul_le_mul_of_nonneg_left hm (by positivity))) ht
    (hf.trans (mul_le_mul_of_nonneg_left (norm_giants d ℓ u) (by positivity)))
    (sqrt_nonneg _) (Nat.cast_nonneg _) hh (spike hi he d ℓ).norm he

theorem residual (H : Range (Fintype.card V) d q ℓ) (hr : ∀ x, (G.nb x).card=d)
    (E : Event d ℓ G) : Centred45.residual G d :=
  ResidualBS50.apply (test H hr E) H.data.hn (Nat.cast_pos.mp H.data.hd)

end BoundBX50
#print axioms BoundBX50.residual
