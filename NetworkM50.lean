module
public import LawM50

@[expose] public section

/-! Charge small-set sparsity to its own exceptional event and absorb the deterministic grid. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
set_option maxHeartbeats 2100000
namespace PaperB.Network
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

def sparse_mixing (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (p₀ ℓ B₀ K R T : ℝ) (m J k₀ d : ℕ) :=
  ∀ [Nonempty (G.State C)] {P κ α b c δ : ℝ} {h : ℕ}
    (_hq : 1 < Fintype.card C)
    (_hJ : 0 < J) (_hm : 0 < m) (_hh : 2*ChoicesM50.threshold ℓ ≤ h) (_hb : 0 ≤ b) (_hc : 0 < c) (_hd : 0 < δ)
    (_F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (_hhℓ : (h:ℝ) ≤ ℓ^2)
    (_spec : Centred45.residual G (exp ℓ))
    (_hscale : J = 1 ∨ b * (2*m*J) ≤ Fintype.card V * log (Fintype.card C))
    (_hfloor : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (_hb₀ : AtomBudget50.cap (6*B₀+1) ≤ P)
    (_hP : 1 ≤ P) (_hr : AtomBudget50.cap P ≤ R) (_hcap : 2 * AtomBudget50.cap R ≤ ℓ)
    (_triangles : Rare44.mass (RegularB50.triangle G) ≤ (Fintype.card V:ℝ)/2048)
    (_h₁ : 32 * 1024 * R ≤ log ℓ)
    (_h₂ : 3200000 * 1024 * (AtomBudget50.cap R)^2 * Fintype.card C ≤ exp ℓ)
    (_poor : BoundsE50.Poor G C p₀ k₀)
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

variable {p₀ ℓ B₀ K R T s c : ℝ} {m J d k₀ k N : ℕ}

open ConstantsK50 InputsK50 DensityM50

omit [Nonempty V] in
theorem from_sparse {G : Network V} (H : ScopeH50.Data (Fintype.card V) d ℓ)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hs : (↑(4*m*(J-1):ℕ):ℝ) ≤ (Fintype.card V:ℝ)*fraction d ℓ)
    (grid : GridD50.params ℓ B₀ k N)
    (reg : ∀ x, (G.nb x).card = d)
    (h : G.counted C p₀ ℓ B₀ K R T m J k₀ k N)
    (hu : SparseM50.small (2*ChoicesM50.threshold ℓ) (fraction d ℓ) G) :
    G.sparse_mixing C p₀ ℓ B₀ K R T m J k₀ d := by
  intro hG P κ α b c δ h' hq hJ hm hh hb hc hd F hhℓ spec
    hscale hfloor hb₀ hP hr hcap triangles h₁ h₂ poor conn hκ hk ha hsmall hbudget hδ inputs
  have hp := (ChoicesM50.params H).min
  have ht : 2*m*(J-1) ≤ 4*m*(J-1) := by gcongr; norm_num
  have pins := ChoicesM50.pins H ((Nat.cast_le.mpr ht).trans hs)
  exact h hq hJ hm (by omega : 0 < h') hb hc hd F H.log hn hhℓ reg spec
    (AppliedM50.transfer hu hs hh) hscale hfloor grid hb₀ hP hr hcap triangles pins h₁ h₂
    poor conn hκ hk ha hsmall hbudget hδ inputs

theorem off_band_sparse
    (D : Off (Fintype.card V) (Fintype.card C) (2*m*(J-1)) k₀ p₀ ℓ s c)
    (hℓ : exp ℓ = (d:ℝ)) (hm : Even (Fintype.card V*d))
    (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hw : Fintype.card C * exp (-Frame45.ratio (Fintype.card C) ℓ) ≤ K*ℓ)
    (hc : ChooseH50.cap K R ≤ ℓ)
    (hs : (↑(4*m*(J-1):ℕ):ℝ) ≤ (Fintype.card V:ℝ)*fraction d ℓ) :
    EnsembleY50.uniform d (fun G : Network V =>
      ¬G.sparse_mixing C p₀ ℓ (B s c) K R (ChooseH50.cap K R) m J k₀ d) ≤
      1/(d:ℝ)^Fintype.card V + 4*exp (-ScopeH50.size (Fintype.card V) d ℓ) +
        2*d*ℓ^13/Fintype.card V := by
  have hd : ScopeH50.Data (Fintype.card V) d ℓ :=
    ⟨D.min,hℓ,hℓ ▸ DensityK50.squared D⟩
  obtain ⟨N,g,_,hu⟩ := off_band_pairs D hℓ hm hK hR hw hc
  exact LawM50.combine d hu (ChoicesM50.probability hd)
    (fun _ => from_sparse hd D.size hs g)

end PaperB.Network
#print axioms PaperB.Network.off_band_sparse
