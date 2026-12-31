module
public import IntegerC50

@[expose] public section

/-! The network theorem with an ordinary edge discrepancy bound. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
set_option maxHeartbeats 2000000
namespace PaperB.Network
variable {V C : Type*} (G : Network V) [Fintype V] [Fintype C]
variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

theorem colouring_of_pair_counts {D p₀ B₀ R P ℓ W₀ T K κ α b c δ : ℝ} {h m J d k₀ k N : ℕ} (hq : 1 < Fintype.card C)
    (hJ : 0 < J) (hm : 0 < m) (hh : 0 < h) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < δ)
    (F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hℓ : exp ℓ = (d : ℝ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hhℓ : (h:ℝ) ≤ ℓ^2) (reg : ∀ x, (G.nb x).card = d)
    (spec : Centred45.residual G (exp ℓ))
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → W.Nonempty → G.incid W < h * W.card)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ Fintype.card V * log (Fintype.card C))
    (hfloor : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (grid : GridD50.params ℓ B₀ k N) (hb₀ : AtomBudget50.cap (6*B₀+1) ≤ P)
    (hP : 1 ≤ P) (hr : AtomBudget50.cap P ≤ R) (hcap : 2 * AtomBudget50.cap R ≤ ℓ)
    (triangles : Rare44.mass (RegularB50.triangle G) ≤ (Fintype.card V:ℝ)/2048)
    (pins : ℓ * (1+exp ℓ) * ((↑(2*m*(J-1) : ℕ) : ℝ)+1) ≤ Fintype.card V)
    (pairs : IntegerC50.Pair G ℓ D)
    (h₁ : 32 * (D^2+D) * R ≤ log ℓ)
    (h₂ : 3200000 * (D^2+D) * (AtomBudget50.cap R)^2 * Fintype.card C ≤ exp ℓ)
    (hw : 1/ℓ ≤ W₀) (hw' : W₀ ≤ 1/16) (hT : 1 ≤ T) (ht' : T ≤ ℓ)
    (cover : CoverB50.cover G (Fintype.card C) R ℓ W₀ T)
    (classes : ObserveU50.Classes G ℓ)
    (bounds : BoundsE50.Bounds G C p₀ ℓ B₀ (2*m*(J-1)) k₀ k N)
    (conn : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ i j : G.State C, G.pin U i = G.pin U j → Relation.ReflTransGen (G.move U) i j)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (ha : α ≤ 1/64)
    (hsmall : 800 * κ * c ≤ α) (hbudget : 4 * exp ℓ ^ 2 ≤ m)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (inputs : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ (i : G.State C) f, FuseSign50.Stars G U R T ℓ κ c α δ i f) :
    let B := Fintype.card V * log (Fintype.card C)
    let L := (B/J+2)*(1+((20 * √(exp ℓ)/(κ*ℓ)+c)/δ)*J)/c
    (∀ f, entropy G.uniform f ≤ L * Chain.localVariance G.uniform (G.siteLaw C (κ*ℓ)) f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent G.uniform g ≤ L *
      ∑ x, tot G.uniform ((G.siteLaw C (κ*ℓ) x).conditionalEnt G.uniform g)) ∧
    (∀ g : G.State C → ℝ, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent G.uniform (G.heat^[t] g) ≤
       exp (-(t:ℝ)/(L*Fintype.card V)) * ent G.uniform g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, L*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y : G.State C,
       |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η) :=
by
  have hr₀ : 0 ≤ R := by
    unfold AtomBudget50.cap at hr
    exact le_trans (by positivity) hr
  have ht := IntegerC50.cut F.hq (by linarith [F.min] : 1 < ℓ) hr₀ pairs h₁ h₂
  exact G.colouring_of_graph_sums hq hJ hm hh hb hc hd F hℓ hn hhℓ reg spec hs hscale hfloor
    grid hb₀ hP hr hcap triangles pins ht hw hw' hT ht' cover classes bounds
    conn hκ hk ha hsmall hbudget hδ inputs

end PaperB.Network
#print axioms PaperB.Network.colouring_of_pair_counts
