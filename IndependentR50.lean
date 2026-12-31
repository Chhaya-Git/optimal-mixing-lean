module
public import RandomR50

@[expose] public section

/-! The entropy and mixing theorem outside an exceptional set of
explicitly bounded probability in the independent-edge model. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
set_option maxHeartbeats 2100000
namespace PaperB.Network
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]

def implication (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (p₀ ℓ B₀ : ℝ) (m J k₀ k N : ℕ) :=
  ∀ [Nonempty (G.State C)] {D R P W₀ T K κ α b c δ : ℝ} {h d : ℕ}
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
    (_pairs : IntegerC50.Pair G ℓ D)
    (_h₁ : 32 * (D^2+D) * R ≤ log ℓ)
    (_h₂ : 3200000 * (D^2+D) * (AtomBudget50.cap R)^2 * Fintype.card C ≤ exp ℓ)
    (_hw : 1/ℓ ≤ W₀) (_hw' : W₀ ≤ 1/16) (_hT : 1 ≤ T) (_ht' : T ≤ ℓ)
    (_cover : CoverB50.cover G (Fintype.card C) R ℓ W₀ T)
    (_classes : ObserveU50.Classes G ℓ)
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

variable {p₀ ℓ B₀ : ℝ} {m J k₀ k N : ℕ}

theorem outside {G : Network V}
    (h : ¬RandomR50.failure G C (2*m*(J-1)) k₀ k N (exp ℓ) p₀ ℓ B₀) :
    G.implication C p₀ ℓ B₀ m J k₀ k N := by
  intro hG D R P W₀ T K κ α b c δ h' d hq hJ hm hh hb hc hd F hℓ hn hhℓ reg spec hs
    hscale hfloor grid hb₀ hP hr hcap triangles pins pairs h₁ h₂ hw hw' hT ht' cover classes
    poor conn hκ hk ha hsmall hbudget hδ inputs
  have bounds : BoundsE50.Bounds G C p₀ ℓ B₀ (2*m*(J-1)) k₀ k N :=
    Classical.byContradiction fun ht => h ⟨spec,poor,ht⟩
  exact G.colouring_of_pair_counts hq hJ hm hh hb hc hd F hℓ hn hhℓ reg spec hs hscale hfloor
    grid hb₀ hP hr hcap triangles pins pairs h₁ h₂ hw hw' hT ht' cover classes bounds
    conn hκ hk ha hsmall hbudget hδ inputs

theorem independent_edges
    (L : ScheduleR50.Schedule (Fintype.card V) (Fintype.card C)
      (2*m*(J-1)) k₀ k N (exp ℓ) p₀ ℓ B₀) :
    ExposeT50.prob (exp ℓ/Fintype.card V)
      (fun s : EdgesT50.Sample V => ¬(EdgesT50.graph s).implication C p₀ ℓ B₀ m J k₀ k N) ≤
      RandomR50.error (Fintype.card V) N (exp ℓ) := by
  exact RandomR50.transfer (Q:=fun G => ¬G.implication C p₀ ℓ B₀ m J k₀ k N) L fun _ h => Classical.byContradiction fun hn => h (outside hn)

end PaperB.Network
#print axioms PaperB.Network.outside
#print axioms PaperB.Network.independent_edges
