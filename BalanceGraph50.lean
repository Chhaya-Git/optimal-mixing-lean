module
public import PinnedB50

@[expose] public section

/-! The empirical reduction through the graph theorem. The hypothesis
on the supply of modest lists has been discharged. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
namespace BalanceGraph50
open PaperB Pins50 Moment50 Transport50
variable {V C : Type*} [Fintype V] [Fintype C]

def Tail (G : Network V) (U : Finset V) (P ℓ κ c α δ : ℝ) (i : G.State C) (f : G.State C → ℝ) :=
  let g := pull U i f
  let n := (Fintype.card (Space G U i):ℝ)
  Rates49.energy (κ*ℓ) g = 2*n → Forms50.second (κ*ℓ) g ≤ n*δ →
    ReduceB50.weighted (κ*ℓ) P ℓ g ≤ 1/256 * Rates49.energy (κ*ℓ) g ∧
    signedBound (κ*ℓ) c α g (weights G U (Fintype.card C) ℓ)

theorem target {G : Network V} {U : Finset V} {R P ℓ W₀ T K κ c α δ : ℝ} {h p : ℕ}
    (F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (D : RegularB50.geometry G ℓ p) (hu : Uᶜ.card ≤ p)
    (hU : sparseClosed G.nb h Uᶜ) (hhℓ : (h:ℝ) ≤ ℓ^2)
    (hP : 1 ≤ P) (hr : AtomBudget50.cap P ≤ R) (hcap : 2 * AtomBudget50.cap R ≤ ℓ)
    (spec : Centred45.residual G (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hw : 1/ℓ ≤ W₀) (hw' : W₀ ≤ 1/16) (hT : 1 ≤ T) (ht' : T ≤ ℓ)
    (cover : CoverB50.cover G (Fintype.card C) R ℓ W₀ T)
    (classes : ObserveU50.Classes G ℓ) (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (hd : 0 < δ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (i : G.State C) (f : G.State C → ℝ)
    (p : Tail G U P ℓ κ c α δ i f) : SelectorGraph50.Tail G U P ℓ κ c α δ i f := by
  intro e d
  obtain ⟨emp,sg⟩ := p e d
  have H := Pins50.frame G U i F hU hhℓ
  have hi : Column50.Induced (Pins50.free G U) G := Column50.induced G Uᶜ
  have M : BulkB50.Hyp (Pins50.free G U) G (Pins50.lists G U i) P R ℓ W₀ T K :=
    ⟨H,hn,hP,hr,hcap,hi,classes,spec,hw,hw',hT,ht',cover⟩
  refine ⟨ApplyB50.marked M (Pins50.bans G U i hU hhℓ (by linarith [F.min]))
    (PinnedB50.marked D U hu i) hκ hk _ hδ ?_ emp,sg⟩
  rw [e]
  linarith only [d,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Space G U i))) hd.le]

end BalanceGraph50

namespace PaperB.Network
variable {V C : Type*} (G : Network V) [Fintype V] [Fintype C]
variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

theorem colouring_of_coarse {R P ℓ W₀ T K κ α b c δ : ℝ} {h m J d : ℕ} (hq : 1 < Fintype.card C)
    (hJ : 0 < J) (hm : 0 < m) (hh : 0 < h) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < δ)
    (F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hℓ : exp ℓ = (d : ℝ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hhℓ : (h:ℝ) ≤ ℓ^2) (reg : ∀ x, (G.nb x).card = d)
    (spec : Centred45.residual G (exp ℓ))
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → W.Nonempty → G.incid W < h * W.card)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ Fintype.card V * log (Fintype.card C))
    (hfloor : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (hP : 1 ≤ P) (hr : AtomBudget50.cap P ≤ R) (hcap : 2 * AtomBudget50.cap R ≤ ℓ)
    (triangles : Rare44.mass (RegularB50.triangle G) ≤ (Fintype.card V:ℝ)/2048)
    (pins : ℓ * (1+exp ℓ) * ((↑(2*m*(J-1) : ℕ) : ℝ)+1) ≤ Fintype.card V)
    (ht : Column50.Cut G (Fintype.card C) R ℓ)
    (hw : 1/ℓ ≤ W₀) (hw' : W₀ ≤ 1/16) (hT : 1 ≤ T) (ht' : T ≤ ℓ)
    (cover : CoverB50.cover G (Fintype.card C) R ℓ W₀ T)
    (classes : ObserveU50.Classes G ℓ)
    (tail : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      ∀ S ⊆ G.nb x \ W, ReduceB50.ordinary (Free45.cut G (W.erase x))
        (Free45.lists G W x i S) P ℓ)
    (conn : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ i j : G.State C, G.pin U i = G.pin U j → Relation.ReflTransGen (G.move U) i j)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (ha : α ≤ 1/64)
    (hsmall : 800 * κ * c ≤ α) (hbudget : 4 * exp ℓ ^ 2 ≤ m)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (inputs : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ (i : G.State C) f, BalanceGraph50.Tail G U P ℓ κ c α δ i f) :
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
  have D : RegularB50.geometry G ℓ (2*m*(J-1)) := by
    refine ⟨F.min,F.deg,?_,triangles,pins⟩
    intro v
    rw [← Finset.card_pos,reg]
    exact Nat.cast_pos.mp (hℓ ▸ exp_pos ℓ : (0:ℝ) < d)
  refine G.colouring_of_selector hq hJ hm hh hb hc hd F hℓ hn hhℓ reg spec hs
    hscale hfloor hP hr hcap ht classes ?_ conn hκ hk ha hsmall hbudget hδ ?_
  · intro W hW sz x hx hw₁ i S hS
    have M : BulkB50.Hyp (Free45.cut G (W.erase x)) G (Free45.lists G W x i S) P R ℓ W₀ T K :=
      ⟨Inherit45.frame F hw₁ hhℓ i S,hn,hP,hr,hcap,Column50.induced G (W.erase x),
        classes,spec,hw,hw',hT,ht',cover⟩
    exact ReduceB50.unmarked M (PinnedB50.ordinary D W sz x i S hS) (tail W hW sz x hx hw₁ i S hS)
  intro U hU sz i f
  exact BalanceGraph50.target F D sz hU hhℓ hP hr hcap spec hn hw hw' hT ht' cover classes
    hκ hk hd hδ i f (inputs U hU sz i f)

end PaperB.Network
#print axioms BalanceGraph50.target
#print axioms PaperB.Network.colouring_of_coarse
