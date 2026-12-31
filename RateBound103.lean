module
public import Graph73

@[expose] public section

/-! The quantitative conclusion of Graph73 with exponent eleven.
The time bound includes the rounding cost of the two half-steps. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}
open Error73
def fast103 (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (d : ℕ) (ℓ : ℝ) :=
  Nonempty (G.State C) ∧
  (∃ L : ℝ, 0 < L ∧ L ≤ 10^12*(d:ℝ)^3*ℓ^11 ∧
    let B := Fintype.card V * log (Fintype.card C)
    (∀ f, entropy G.uniform f ≤ L * Chain.localVariance G.uniform (G.siteLaw C (10000*ℓ)) f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent G.uniform g ≤ L *
      ∑ x, tot G.uniform ((G.siteLaw C (10000*ℓ) x).conditionalEnt G.uniform g)) ∧
    (∀ g : G.State C → ℝ, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent G.uniform (G.heat^[t] g) ≤
       exp (-(t:ℝ)/(L*Fintype.card V)) * ent G.uniform g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, L*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y : G.State C,
       |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η))


end PaperB.Network
end

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Real
set_option maxHeartbeats 1800000

private lemma log_increment103 {a : ℝ} (ha : 0 < a) :
    a/(1+a) ≤ log (1+a) := by
  have hp : 0 < 1+a := by positivity
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv,inv_eq_one_div] at h
  have he : a/(1+a) + 1/(1+a) = 1 := by field_simp; ring
  linarith only [h,he]

private lemma log_ratio103 {n q η : ℝ} (hq : 2 ≤ q) (hn : q ≤ n)
    (hη : 0 < η) (hη' : η ≤ 1/2) :
    1/2 ≤ log (n/η) ∧ log (n*log q/log (1+η)) ≤ 2*log (n/η) := by
  have hq₀ : 0 < q := by linarith only [hq]
  have hn₀ := hq₀.trans_le hn
  have hl : η/2 ≤ log (1+η) :=
    (div_le_div_of_nonneg_left hη.le (by positivity) (by linarith only [hη'])).trans
      (log_increment103 hη)
  have hy : 0 < log (1+η) := lt_of_lt_of_le (by positivity) hl
  have hu := log_pos (show 1 < q by linarith only [hq])
  have hr : 2 ≤ n/η := (le_div_iff₀ hη).mpr (by linarith only [hq,hn,hη'])
  constructor
  · have h := log_increment103 (show (0:ℝ) < 1 by norm_num)
    norm_num only [one_add_one_eq_two] at h
    exact h.trans (log_le_log (by norm_num) hr)
  have hs : n*log q/log (1+η) ≤ (n/η)^2 := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hl).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hη' hu.le,hn,log_le_sub_one_of_pos hq₀]
  have h := log_le_log (by positivity) hs
  rw [log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

/-- The bound applies at every integer time above the displayed threshold,
simultaneously for all pairs of initial and target colourings. -/
theorem rate103 {V : Type*} [Fintype V] {G : Network V} {d q : ℕ} [Nonempty (Fin q)]
    (hm : G.fast103 (Fin q) d (log d)) (hq : 2 ≤ q) (hn : q ≤ Fintype.card V)
    (hl : 1 ≤ log (d:ℝ)) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/2) (t : ℕ)
    (ht : 8*10^12*(d:ℝ)^3*(log d)^11*Fintype.card V*log (Fintype.card V/η) ≤ t)
    (x y : G.State (Fin q)) :
    |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x /
      G.uniform y - 1| ≤ η := by
  obtain ⟨_,L,hL,hmax,hall⟩ := hm
  have h := hall.2.2.2 η hη (t/2) t
  rw [Fintype.card_fin] at h
  apply h _ (by omega) x y
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (q:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hn₂ := hq'.trans hn'
  obtain ⟨ha,hb⟩ := log_ratio103 hq' hn' hη hη'
  have hd : 1 ≤ (d:ℝ) := by
    by_cases hz : d = 0
    · simp [hz] at hl
      linarith only [hl]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hbig : 1 ≤ (d:ℝ)^3*(log d)^11*Fintype.card V*log (Fintype.card V/η) := by
    have hu := mul_le_mul hn₂ ha (by norm_num) (Nat.cast_nonneg _)
    have hs : 1 ≤ (d:ℝ)^3*(log d)^11 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hd) (one_le_pow₀ hl)
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hs (by linarith only [hu])
  have ht' : 2 ≤ t := by exact_mod_cast (show (2:ℝ) ≤ t by linarith only [ht,hbig])
  have hh : (t:ℝ) ≤ 4*↑(t/2 : ℕ) := by exact_mod_cast (show t ≤ 4*(t/2) by omega)
  refine (mul_le_mul_of_nonneg_left hb
    (mul_nonneg hL.le (Nat.cast_nonneg (Fintype.card V)))).trans ?_
  have hlog : 0 ≤ log (Fintype.card V/η) := by linarith only [ha]
  linarith only [ht,hh,mul_le_mul_of_nonneg_right hmax
    (mul_nonneg (Nat.cast_nonneg (Fintype.card V)) hlog)]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.rate103
