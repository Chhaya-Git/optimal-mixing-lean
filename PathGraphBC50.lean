module
public import Graph66
public import Routes50Replay

@[expose] public section

/-! Graph66 with the closure threshold fixed, nonemptiness proved on the spectral event and connectivity reduced to the ambient chromatic number. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}
def path_mixing (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (ℓ R T : ℝ) (m J : ℕ) :=
  Centred45.residual G (exp ℓ) → Nonempty (G.State C) ∧
  (TargetBB50.Small G C → ∀ {C₀ J₀ j₀ : ℝ} {κ α c δ : ℝ}
    (_hJ : 0 < J) (_hc : 0 < c) (_hd : 0 < δ)
    (_sp : Join66.Spatial G ℓ C₀ J₀ j₀)
    (_hκ : 10000 ≤ κ) (_hk : κ ≤ ℓ) (_ha : α ≤ 1/64)
    (_hsmall : 800 * κ * c ≤ α) (_hbudget : 4 * exp ℓ ^ 2 ≤ m)
    (_hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (_inputs : ∀ U : Finset V, sparseClosed G.nb (2*ChoicesM50.threshold ℓ) Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ (i : G.State C) f, Join66.Inputs G U R T ℓ κ c α δ C₀ J₀ j₀ i f),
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

omit [Nonempty V] in
theorem from_paths {G : Network V}
    (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (h : G.spatial_mixing C ℓ R (T K) m J)
    (hp : PathsBB50.paths G C d m J ℓ) :
    G.path_mixing C ℓ R (T K) m J := by
  intro spec
  have hs : Centred45.residual G d := H.degree ▸ spec
  obtain ⟨hn,hc⟩ := hp hs
  refine ⟨hn,?_⟩
  intro small C₀ J₀ j₀ κ α c δ hJ hc₀ hd sp hκ hk ha hsmall hbudget hδ inputs
  let _ : Nonempty (G.State C) := hn
  have hc' := FibreBB50.choice H
  have hh : (↑(2*ChoicesM50.threshold ℓ:ℕ):ℝ) ≤ ℓ^2 := by
    refine (Nat.cast_le.mpr (Nat.le_of_add_right_le hc')).trans ?_
    exact (HypBA50.sub_card H.range).trans
      (le_self_pow₀ (by linarith [H.min]) (by decide : 2 ≠ 0))
  exact h hJ le_rfl hc₀ hd hh spec sp (hc small _ hc') hκ hk ha hsmall hbudget hδ inputs

def path_error (n d : ℕ) (ℓ : ℝ) := spatial_error n d ℓ + ProbabilityBA50.error n d ℓ

theorem off_band_paths
    (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (hm : Even (Fintype.card V*d)) :
    EnsembleY50.uniform d (fun G : Network V =>
      ¬G.path_mixing C ℓ R (T K) m J) ≤ path_error (Fintype.card V) d ℓ :=
  LawM50.combine d (off_band_spatial H hm) (PathsBB50.probability H hm)
    (fun _ _ => from_paths H)

end PaperB.Network
#print axioms PaperB.Network.off_band_paths
