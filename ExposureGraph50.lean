module
public import FixedD50

@[expose] public section

/-! A deterministic theorem using only exposure conditions for
the empirical part. The signed input is separate. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
namespace ExposureGraph50
open PaperB Pins50 Moment50 Transport50
variable {V C : Type*} [Fintype V] [Fintype C]

def Signed (G : Network V) (U : Finset V) (ℓ κ c α δ : ℝ) (i : G.State C) (f : G.State C → ℝ) :=
  let g := pull U i f
  let n := (Fintype.card (Space G U i):ℝ)
  Rates49.energy (κ*ℓ) g = 2*n → Forms50.second (κ*ℓ) g ≤ n*δ →
    signedBound (κ*ℓ) c α g (weights G U (Fintype.card C) ℓ)

theorem target {G : Network V} {U : Finset V} {p₀ B₀ ℓ K κ c α δ : ℝ} {h k₀ k N : ℕ}
    (F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hU : sparseClosed G.nb h Uᶜ) (hhℓ : (h:ℝ) ≤ ℓ^2)
    (i : G.State C) (g : ApplyD50.grids (Pins50.free G U) (Pins50.lists G U i) ℓ B₀ k N)
    (d₀ : FixedD50.all (Pins50.free G U) (Pins50.lists G U i) ℓ p₀ k₀ k)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (hd : 0 < δ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (f : G.State C → ℝ)
    (p : Signed G U ℓ κ c α δ i f) : GridGraph50.Tail G U k N B₀ ℓ κ c α δ i f := by
  refine ⟨g,?_⟩
  dsimp only
  intro e d
  have H := Pins50.frame G U i F hU hhℓ
  refine ⟨FixedD50.marked H hn d₀
    (Pins50.bans G U i hU hhℓ (by linarith [F.min])) hκ hk _ hδ ?_,p e d⟩
  rw [e]
  linarith only [d,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Space G U i))) hd.le]

end ExposureGraph50

namespace PaperB.Network
variable {V C : Type*} (G : Network V) [Fintype V] [Fintype C]
variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

theorem colouring_of_exposure {p₀ B₀ R P ℓ W₀ T K κ α b c δ : ℝ} {h m J d k₀ k N : ℕ} (hq : 1 < Fintype.card C)
    (hJ : 0 < J) (hm : 0 < m) (hh : 0 < h) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < δ)
    (F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hℓ : exp ℓ = (d : ℝ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hhℓ : (h:ℝ) ≤ ℓ^2) (reg : ∀ x, (G.nb x).card = d)
    (spec : Centred45.residual G (exp ℓ))
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → W.Nonempty → G.incid W < h * W.card)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ Fintype.card V * log (Fintype.card C))
    (hfloor : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (D : GridD50.params ℓ B₀ k N) (hb₀ : AtomBudget50.cap (6*B₀+1) ≤ P)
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
      ∀ (i : G.State C) f, ExposureGraph50.Signed G U ℓ κ c α δ i f) :
    let B := Fintype.card V * log (Fintype.card C)
    let L := (B/J+2)*(1+(((↑(d+1 : ℕ) : ℝ)+c)/δ)*J)/c
    (∀ f, entropy G.uniform f ≤ L * Chain.localVariance G.uniform (G.siteLaw C (κ*ℓ)) f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent G.uniform g ≤ L *
      ∑ x, tot G.uniform ((G.siteLaw C (κ*ℓ) x).conditionalEnt G.uniform g)) ∧
    (∀ g : G.State C → ℝ, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent G.uniform (G.heat^[t] g) ≤
       exp (-(t:ℝ)/(L*Fintype.card V)) * ent G.uniform g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, L*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y : G.State C,
       |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η) :=
by
  refine G.colouring_of_grid hq hJ hm hh hb hc hd F hℓ hn hhℓ reg spec hs
    hscale hfloor D hb₀ hP hr hcap triangles pins ht hw hw' hT ht'
    cover classes ?_ conn hκ hk ha hsmall hbudget hδ ?_
  · intro W hW sz x hx hw₁ i S hS
    obtain ⟨g,he⟩ := ordinary W hW sz x hx hw₁ i S hS
    exact ⟨g,FixedD50.unmarked (Inherit45.frame F hw₁ hhℓ i S) hn he⟩
  intro U hU sz i f
  obtain ⟨g,he⟩ := marked U hU sz i
  exact ExposureGraph50.target F hU hhℓ i g he hn hκ hk hd hδ f (inputs U hU sz i f)

end PaperB.Network
#print axioms ExposureGraph50.target
#print axioms PaperB.Network.colouring_of_exposure
