module
public import Scalar69

@[expose] public section

/-! Reduction to a deterministic missing-colour estimate and scalar conditions. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}
def mean_mixing (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (ℓ R T : ℝ) (m J : ℕ) :=
  Centred45.residual G (exp ℓ) → Nonempty (G.State C) ∧
  (∀ {C₀ : ℝ} {κ α c δ : ℝ}
    (_hJ : 0 < J) (_hc : 0 < c) (_hd : 0 < δ)
    (_h₀ : 0 ≤ C₀) (_js : Cut62.JS G ℓ C₀ (exp ℓ / Fintype.card V))
    (_hκ : 10000 ≤ κ) (_hk : κ ≤ ℓ) (_ha : α ≤ 1/64)
    (_hsmall : 800 * κ * c ≤ α) (_hbudget : 4 * exp ℓ ^ 2 ≤ m)
    (_hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    {b v ε : ℝ} (_miss : Mean69.Miss G (exp ℓ) (1/b) v ε)
    (_hd0 : 10^12 ≤ exp ℓ)
    (_hk0 : (↑(2*m*(J-1):ℕ):ℝ) ≤ Fintype.card V /4096)
    (_inputs : Mean69.Scalars R T ℓ κ c α δ C₀ (ThresholdBD50.radius (Fintype.card V) ℓ)
      (ThresholdBD50.limit ℓ) (Fintype.card V) (2*m*(J-1):ℕ) (Fintype.card V/exp ℓ) b v ε),
    let B := Fintype.card V * log (Fintype.card C)
    let L := (B/J+2)*(1+((20 * √(exp ℓ)/(κ*ℓ)+c)/δ)*J)/c
    (∀ f, entropy G.uniform f ≤ L * Chain.localVariance G.uniform (G.siteLaw C (κ*ℓ)) f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent G.uniform g ≤ L *
      ∑ x, tot G.uniform ((G.siteLaw C (κ*ℓ) x).conditionalEnt G.uniform g)) ∧
    (∀ g : G.State C → ℝ, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent G.uniform (G.heat^[t] g) ≤
       exp (-(t:ℝ)/(L*Fintype.card V)) * ent G.uniform g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, L*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y : G.State C,
       |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η))


def mean_error (n d : ℕ) (ℓ : ℝ) :=
  target_error n d ℓ + (SizeG50.cost n d 8 2 + SizeG50.cost n d 2 1/(n/exp ℓ))

theorem off_band_mean
    (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (hm : Even (Fintype.card V*d)) :
    EnsembleY50.uniform d (fun G : Network V =>
      ¬G.mean_mixing C ℓ R (T K) m J) ≤ mean_error (Fintype.card V) d ℓ := by
  have hr : 0 < (Fintype.card V:ℝ)/exp ℓ := by positivity
  have ht := GeometryG50.triangles H.range.data hr
  simp only [←not_le] at ht
  refine LawM50.combine d (off_band_target H hm)
    (LawM50.combine d (GeometryG50.single H.range.data) ht
      (fun _ _ => And.intro)) ?_
  rintro G reg h ⟨hu,ht⟩ spec
  obtain ⟨hn,hc⟩ := h spec
  refine ⟨hn,?_⟩
  intro C₀ κ α c δ hJ hc₀ hd h₀ js hκ hk ha hsmall hbudget hδ b v ε miss hd0 hk0 inputs
  refine hc hJ hc₀ hd h₀ js hκ hk ha hsmall hbudget hδ ?_
  intro U hU hsz i f
  have hc' := FibreBB50.choice H
  have hh : (↑(2*ChoicesM50.threshold ℓ:ℕ):ℝ) ≤ ℓ^2 := by
    refine (Nat.cast_le.mpr (Nat.le_of_add_right_le hc')).trans ?_
    exact (HypBA50.sub_card H.range).trans
      (le_self_pow₀ (by linarith [H.min]) (by decide : 2 ≠ 0))
  have F := FrameG50.frame H.off_data H.degree H.pos hr' (weight64 H) H.large reg hu
  have h' := Pins50.frame G U i F hU hh
  have e (x : V) : ((G.nb x).card:ℝ) ≤ exp ℓ := by rw [reg,H.degree]
  have he : (Fintype.card V:ℝ)/exp ℓ ≤ Fintype.card V/4096 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  exact Vacant67.apply_inputs spec (Smooth68.give (Feasible49.nonneg h' G)
    (Mean69.main miss spec hd0 e (Nat.cast_le.mpr hsz) hk0 ht he inputs))

#print axioms off_band_mean
end PaperB.Network

