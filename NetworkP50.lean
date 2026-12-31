module
public import PairsP50

@[expose] public section

/-! The lower cut and covering conditions follow simultaneously outside the displayed error. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
set_option maxHeartbeats 2100000
namespace PaperB.Network
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

def counted (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (p₀ ℓ B₀ K R T : ℝ) (m J k₀ k N : ℕ) :=
  ∀ [Nonempty (G.State C)] {P κ α b c δ : ℝ} {h d : ℕ}
    (_hq : 1 < Fintype.card C)
    (_hJ : 0 < J) (_hm : 0 < m) (_hh : 0 < h) (_hb : 0 ≤ b) (_hc : 0 < c) (_hd : 0 < δ)
    (_F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (_hℓ : exp ℓ = (d : ℝ)) (_hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (_hhℓ : (h:ℝ) ≤ ℓ^2) (_reg : ∀ x, (G.nb x).card = d)
    (_spec : Centred45.residual G (exp ℓ))
    (_hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → W.Nonempty → G.incid W < h * W.card)
    (_hscale : J = 1 ∨ b * (2*m*J) ≤ Fintype.card V * log (Fintype.card C))
    (_hfloor : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (_grid : GridD50.params ℓ B₀ k N) (_hb₀ : AtomBudget50.cap (6*B₀+1) ≤ P)
    (_hP : 1 ≤ P) (_hr : AtomBudget50.cap P ≤ R) (_hcap : 2 * AtomBudget50.cap R ≤ ℓ)
    (_triangles : Rare44.mass (RegularB50.triangle G) ≤ (Fintype.card V:ℝ)/2048)
    (_pins : ℓ * (1+exp ℓ) * ((↑(2*m*(J-1) : ℕ) : ℝ)+1) ≤ Fintype.card V)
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

variable {p₀ ℓ B₀ K R W₀ T s c : ℝ} {m J d k₀ k N : ℕ}

theorem from_tests {G : Network V}
    (B : BandH50.Band (Fintype.card V) d (Fintype.card C) ℓ K R W₀ T)
    (hw : 1/ℓ ≤ W₀)
    (h : ¬RandomR50.failure G C (2*m*(J-1)) k₀ k N (exp ℓ) p₀ ℓ B₀)
    (hu : ¬PairsP50.failure G ℓ)
    (he : CoverH50.all G (Fintype.card C) ℓ R W₀ T) :
    G.counted C p₀ ℓ B₀ K R T m J k₀ k N := by
  intro hG P κ α b c δ h' d' hq hJ hm hh hb hc hd F hℓ hn hhℓ reg spec hs
    hscale hfloor grid hb₀ hP hr hcap triangles pins h₁ h₂
    poor conn hκ hk ha hsmall hbudget hδ inputs
  have hh₁ : CutsC50.Lower G ℓ 1024 := Classical.byContradiction fun hf => hu ⟨spec,hf⟩
  have cut := TransferC50.cut B.colors (by linarith [B.data.hl]) B.hR.le hh₁ h₁ h₂
  exact G.colouring_of_graph_sums hq hJ hm hh hb hc hd F hℓ hn hhℓ reg spec hs hscale hfloor
    grid hb₀ hP hr hcap triangles pins cut hw B.wn (by linarith [B.big]) B.narrow
    he.2 he.1 (p₀:=p₀) (k₀:=k₀) (Classical.byContradiction fun hf => h ⟨spec,poor,hf⟩)
    conn hκ hk ha hsmall hbudget hδ inputs

open ConstantsK50 InputsK50 ScalesD50

theorem off_band_pairs
    (D : Off (Fintype.card V) (Fintype.card C) (2*m*(J-1)) k₀ p₀ ℓ s c)
    (hℓ : exp ℓ = (d:ℝ)) (hm : Even (Fintype.card V*d))
    (hK : 1 ≤ K) (hR : 1 ≤ R)
    (hw : Fintype.card C * exp (-Frame45.ratio (Fintype.card C) ℓ) ≤ K*ℓ)
    (hc : ChooseH50.cap K R ≤ ℓ) :
    let T := ChooseH50.cap K R
    ∃ N, GridD50.params ℓ (B s c) (level s c ℓ) N ∧ (r N)^2 ≤ 4*ℓ ∧
    EnsembleY50.uniform d (fun G : Network V =>
      ¬G.counted C p₀ ℓ (B s c) K R T m J k₀ (level s c ℓ) N) ≤
      1/(d:ℝ)^Fintype.card V + 4*exp (-ScopeH50.size (Fintype.card V) d ℓ) := by
  have hd : ScopeH50.Data (Fintype.card V) d ℓ :=
    ⟨D.min,hℓ,hℓ ▸ DensityK50.squared D⟩
  have he : Frame45.ratio (Fintype.card C) ℓ = BandH50.ratio d (Fintype.card C) :=
    by rw [Frame45.ratio,hℓ]; rfl
  have h₁ := D.lower
  have h₂ := D.upper
  rw [he] at h₁ h₂ hw
  obtain ⟨H,hW⟩ := ChooseH50.band hK hR hd D.colors h₁ h₂ hw hc
  obtain ⟨N,g,hn,hu⟩ := off_band_exposure D hℓ hm
  have h₃ := UnionH50.two
    (Q:=fun G : Network V => PairsP50.failure G ℓ ∨
      ¬CoverH50.all G (Fintype.card C) ℓ R (ChooseH50.slack ℓ K R) (ChooseH50.cap K R))
    d (fun _ h => h)
  have h₄ := h₃.trans (add_le_add (PairsP50.probability hd) (CoverH50.probability H))
  refine ⟨N,g,hn,le_trans (UnionH50.two d ?_) ((add_le_add hu h₄).trans (le_of_eq (by ring)))⟩
  intro G hG
  by_contra! h
  exact hG (from_tests H hW h.1 h.2.1 h.2.2)

end PaperB.Network
#print axioms PaperB.Network.off_band_pairs
