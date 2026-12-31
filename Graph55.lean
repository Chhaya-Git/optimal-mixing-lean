module
public import Local55
public import Fuse50Replay

@[expose] public section

/-! Pay the charge for insufficient backgrounds by the complete
source estimate. No empirical tail assumption remains. -/

noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48 Moves49 Rates49 Lift52
open SparseS50 SourceB50 SelectS50 Incoming50 BulkB50 JointB50
open Background54
namespace Pay55
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {b u P R T ℓ b₀ p₀ : ℝ} {m k₀ N : ℕ} {x : V} {i : C} {s t : LState G L}


variable {A : Network V} {κ δ W K : ℝ}
variable (f : LState G L → ℝ)

/-- On insufficient backgrounds the coefficient A₀ is charged only on
their own lifted energy. -/
def Required (u R T ℓ c α δ p : ℝ) (w : V → V → ℝ) :=
  ∃ b W a k z A₀ : ℝ,
    1 ≤ b ∧ b ≤ u ∧ b ≤ T*ℓ ∧ R*(1+b) ≤ ℓ ∧ 2 ≤ W ∧ u ≤ W*b ∧
    0 ≤ a ∧ 0 ≤ k ∧ 0 ≤ z ∧ 0 ≤ A₀ ∧
    a + A₀*(8/ℓ) + z*W*64*(δ/2+p) ≤ c/2 ∧ k*W ≤ α/2 ∧
    ∀ i t, Rows55.LocalData f u b i t w a k z (A₀*charge f u b T ℓ i t)

end Pay55

open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
namespace Signs55
open PaperB Pins50 Moment50 Transport50
variable {V C : Type*} [Fintype V] [Fintype C]

def Stars (G : Network V) (U : Finset V) (R T ℓ κ c α δ : ℝ) (i : G.State C) (f : G.State C → ℝ) :=
  let g := pull U i f
  let n := (Fintype.card (Space G U i):ℝ)
  Rates49.energy (κ*ℓ) g = 2*n → Forms50.second (κ*ℓ) g ≤ n*δ →
    Pay55.Required g (κ*ℓ) R T ℓ c α δ (Lift52.price ℓ κ) (weights G U (Fintype.card C) ℓ)

theorem target {G : Network V} {U : Finset V} {R T ℓ κ c α δ : ℝ} {i : G.State C}
    {f : G.State C → ℝ} (z : Stars G U R T ℓ κ c α δ i f) :
    FuseSign50.Stars G U R T ℓ κ c α δ i f := by
  intro e d
  obtain ⟨b,W,a,k,g,A,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,u⟩ := z e d
  exact ⟨b,W,a,k,g,A,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,
    fun i t => Rows55.supply _ _ _ _ _ (u i t)⟩
end Signs55

namespace PaperB.Network
variable {V C : Type*} (G : Network V) [Fintype V] [Fintype C]
variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

theorem colouring_of_branches {p₀ B₀ R P ℓ W₀ T K κ α b c δ : ℝ} {h m J d k₀ k N : ℕ} (hq : 1 < Fintype.card C)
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
    (ht : Column50.Cut G (Fintype.card C) R ℓ)
    (hw : 1/ℓ ≤ W₀) (hw' : W₀ ≤ 1/16) (hT : 1 ≤ T) (ht' : T ≤ ℓ)
    (cover : CoverB50.cover G (Fintype.card C) R ℓ W₀ T)
    (classes : ObserveU50.Classes G ℓ)
    (ordinary : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      ∀ S ⊆ G.nb x \ W, GridD50.grid (Free45.cut G (W.erase x))
        (Free45.lists G W x i S) ℓ B₀ k N x ∧
        InitialD50.fixed (Free45.cut G (W.erase x)) (Free45.lists G W x i S) ℓ p₀ k₀ k x)
    (marked : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ i : G.State C, ApplyD50.grids (Pins50.free G U) (Pins50.lists G U i) ℓ B₀ k N ∧
        FixedD50.all (Pins50.free G U) (Pins50.lists G U i) ℓ p₀ k₀ k)
    (conn : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ i j : G.State C, G.pin U i = G.pin U j → Relation.ReflTransGen (G.move U) i j)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (ha : α ≤ 1/64)
    (hsmall : 800 * κ * c ≤ α) (hbudget : 4 * exp ℓ ^ 2 ≤ m)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (inputs : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ (i : G.State C) f, Signs55.Stars G U R T ℓ κ c α δ i f) :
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
  exact G.colouring_of_exposure_and_stars hq hJ hm hh hb hc hd F hℓ hn hhℓ reg spec hs
    hscale hfloor grid hb₀ hP hr hcap triangles pins ht hw hw' hT ht' cover classes
    ordinary marked conn hκ hk ha hsmall hbudget hδ
    (fun U l s i f => Signs55.target (inputs U l s i f))

end PaperB.Network
#print axioms PaperB.Network.colouring_of_branches
