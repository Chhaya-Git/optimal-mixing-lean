module
public import AccuracyTime103

@[expose] public section

/-! Gap and pointwise accuracy for the ordinary discrete-time heat bath. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}
open Chain
variable {G : Network V}

omit [Nonempty C] in
theorem heat_gap103 {r u : ℝ}
    (hgap : Walk.Accuracy.gap G.uniform (G.siteLaw C u) r)
    (f : G.State C → ℝ) (hf : tot G.uniform f = 0) :
    r / Fintype.card V * mass G.uniform f ≤
      mass G.uniform f - pair G.uniform (G.heat f) f := by
  have hr := (hgap f hf).trans (Chain.drop_rates G.uniform_pos (G.amp_bound u) f)
  have hm := Walk.Accuracy.mixed G.uniform_pos (G.siteLaw C u) f f
  rw [G.step_eq] at hm
  simp only [pair_self] at hm
  have he : (∑ x, mass G.uniform ((G.siteLaw C u x).avg G.uniform f)) +
      Chain.localVariance G.uniform (G.siteLaw C u) f =
      (Fintype.card V:ℝ)*mass G.uniform f := by
    simp only [Chain.localVariance, ← sum_add_distrib, Walk.projection G.uniform_pos,
      sum_const,card_univ,nsmul_eq_mul]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hr,hm,he]

/-- The conclusions of Graph73 together with a Poincaré inequality
for a single update and a separate cost for the requested accuracy. -/
def accurate103 (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (d : ℕ) (ℓ : ℝ) :=
  G.fast103 C d ℓ ∧
  (∀ f : G.State C → ℝ, tot G.uniform f = 0 →
    (1/(2*10^10))/Fintype.card V * mass G.uniform f ≤
      mass G.uniform f - pair G.uniform (G.heat f) f) ∧
  (∀ η : ℝ, 0 < η → η ≤ 1 → ∀ t : ℕ,
    10^14*(d:ℝ)^3*ℓ^11*Fintype.card V*log (Fintype.card V) +
      2*10^10*Fintype.card V*log (1/η) ≤ (t:ℝ) → ∀ x y : G.State C,
    |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x /
      G.uniform y - 1| ≤ η)

theorem accurate103_of_gap (H : ScopeH50.Data (Fintype.card V) d ℓ)
    (hn : (d:ℝ)^6 ≤ Fintype.card V) (hq : 2 ≤ Fintype.card C) (hqd : Fintype.card C ≤ d)
    (hm : G.fast103 C d ℓ)
    (hgap : Walk.Accuracy.gap G.uniform (G.siteLaw C (10000*ℓ)) (1/(2*10^10))) :
    G.accurate103 C d ℓ := by
  refine ⟨hm,heat_gap103 hgap,?_⟩
  obtain ⟨hstate,L,hL,hb,_,_,_,warm⟩ := hm
  let _ : Nonempty (G.State C) := hstate
  intro η he he' t ht x y
  obtain ⟨k,j,hk,hj,hkj⟩ := time103 H hn hq hqd he he' ht
  have hk' : L*Fintype.card V*
      log (Fintype.card V*log (Fintype.card C)/log (1+1/2)) ≤ (k:ℝ) := by
    by_cases h₀ : 0 ≤ log (Fintype.card V*log (Fintype.card C)/log (1+1/2))
    · exact le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)) h₀) hk
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h₀))
      (Nat.cast_nonneg _)
  have warm' : ∀ x y : G.State C,
      |Walk.transition G.uniform (G.siteLaw C (10000*ℓ)) (k+k) x y / G.uniform y - 1| ≤ 1/2 := by
    simpa only [Walk.transition,G.step_eq] using warm (1/2) (by norm_num) k (k+k) hk' le_rfl
  have hj' : Fintype.card V*log (1/η)/(1/(2*10^10)) ≤ (j:ℝ) := by linarith only [hj]
  have out := Walk.Accuracy.additional_time G.uniform_pos G.uniform_sum (G.amp_bound _)
    hgap (by norm_num) warm' he hj' (show k+k+(k+k)+j ≤ t by omega) x y
  simpa only [Walk.transition,G.step_eq] using out

#print axioms PaperB.Network.heat_gap103
#print axioms PaperB.Network.accurate103_of_gap
end PaperB.Network
