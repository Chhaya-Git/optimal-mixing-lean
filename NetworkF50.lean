module
public import ScaleF50

@[expose] public section

/-! Off-band graph theorem with the positive fraction, graph exposure, sparsity and local geometry derived. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
set_option maxHeartbeats 2100000
namespace PaperB.Network
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

def fraction_mixing (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (ℓ R T : ℝ) (m J : ℕ) :=
  ∀ [Nonempty (G.State C)] {κ α c δ : ℝ} {h : ℕ}
    (_hJ : 0 < J) (_hh : 2*ChoicesM50.threshold ℓ ≤ h) (_hc : 0 < c) (_hd : 0 < δ)
    (_hhℓ : (h:ℝ) ≤ ℓ^2)
    (_spec : Centred45.residual G (exp ℓ))
    (_conn : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ i j : G.State C, G.pin U i = G.pin U j → Relation.ReflTransGen (G.move U) i j)
    (_hκ : 10000 ≤ κ) (_hk : κ ≤ ℓ) (_ha : α ≤ 1/64)
    (_hsmall : 800 * κ * c ≤ α) (_hbudget : 4 * exp ℓ ^ 2 ≤ m)
    (_hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (_inputs : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ (i : G.State C) f, FuseSign50.Stars G U R T ℓ κ c α δ i f),
    let B := Fintype.card V * log (Fintype.card C)
    let L := (B/J+2)*(1+((20 * √(exp ℓ)/(κ*ℓ)+c)/δ)*J)/c
    (∀ f, entropy G.uniform f ≤ L * Chain.localVariance G.uniform (G.siteLaw C (κ*ℓ)) f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent G.uniform g ≤ L *
      ∑ x, tot G.uniform ((G.siteLaw C (κ*ℓ) x).conditionalEnt G.uniform g)) ∧
    (∀ g : G.State C → ℝ, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent G.uniform (G.heat^[t] g) ≤
       exp (-(t:ℝ)/(L*Fintype.card V)) * ent G.uniform g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, L*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y : G.State C,
       |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η)

open PresetF50 RegimeF50
variable {ℓ K : ℝ} {m J d : ℕ}

omit [Nonempty V] in
theorem from_fraction {G : Network V}
    (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (h : G.graph_mixing C (99/100) ℓ B R (T K) m J (RangeF50.threshold ℓ) d)
    (hp : BoundsE50.Poor G C (99/100) (RangeF50.threshold ℓ)) :
    G.fraction_mixing C ℓ R (T K) m J := by
  intro hG κ α c δ v hJ hh hc hd hhℓ spec conn hκ hk ha hsmall hbudget hδ inputs
  have hm : 0 < m :=
    Nat.cast_pos.mp ((by positivity : 0 < 4*exp ℓ^2).trans_le hbudget)
  exact h (P:=P) H.range.many hJ hm hh (ScaleF50.nonnegative H) hc hd hhℓ spec
    (ScaleF50.scale H hJ) (ScaleF50.floor H) le_rfl hp' le_rfl
    (linear H.pos H.large) (first H.pos H.large) H.cap hp
    conn hκ hk ha hsmall hbudget hδ inputs

def fraction_error (n d : ℕ) (ℓ : ℝ) := graph_error n d ℓ + exp (-(n*ℓ/50))

theorem off_band_fraction
    (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (hm : Even (Fintype.card V*d)) :
    EnsembleY50.uniform d (fun G : Network V =>
      ¬G.fraction_mixing C ℓ R (T K) m J) ≤ fraction_error (Fintype.card V) d ℓ := by
  have hw : Fintype.card C * exp (-Frame45.ratio (Fintype.card C) ℓ) ≤ K*ℓ := by
    rw [Frame45.ratio,H.degree,← neg_div]
    exact H.window
  exact LawM50.combine d
    (off_band_geometry H.off_data H.degree hm H.pos hr' hw H.large H.budget)
    (FractionF50.probability H.range hm) (fun _ _ => from_fraction H)

end PaperB.Network
#print axioms PaperB.Network.off_band_fraction
