module
public import ApplyS50

@[expose] public section

/-! The empirical reduction through the graph theorem. The hypothesis
on short users of individual colours has been discharged. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
namespace SelectorGraph50
open PaperB Pins50 Moment50 Transport50
variable {V C : Type*} [Fintype V] [Fintype C]

def Tail (G : Network V) (U : Finset V) (P ℓ κ c α δ : ℝ) (i : G.State C) (f : G.State C → ℝ) :=
  let g := pull U i f
  let n := (Fintype.card (Space G U i):ℝ)
  Rates49.energy (κ*ℓ) g = 2*n → Forms50.second (κ*ℓ) g ≤ n*δ →
    ReduceS50.weighted (κ*ℓ) P ℓ g ≤ 1/128 * Rates49.energy (κ*ℓ) g ∧
    signedBound (κ*ℓ) c α g (weights G U (Fintype.card C) ℓ)

theorem target {G : Network V} {U : Finset V} {R P ℓ K κ c α δ : ℝ} {h : ℕ}
    (F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hU : sparseClosed G.nb h Uᶜ) (hhℓ : (h:ℝ) ≤ ℓ^2)
    (hP : 1 ≤ P) (hr : AtomBudget50.cap P ≤ R) (hcap : 2 * AtomBudget50.cap R ≤ ℓ)
    (spec : Centred45.residual G (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (classes : ObserveU50.Classes G ℓ) (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (hd : 0 < δ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (i : G.State C) (f : G.State C → ℝ)
    (p : Tail G U P ℓ κ c α δ i f) : UsageGraph50.Tail G U R ℓ κ c α δ i f := by
  have hpr : P ≤ R := by unfold AtomBudget50.cap at hr; linarith [Real.add_one_le_exp (4*P)]
  intro e d
  obtain ⟨emp,sg⟩ := p e d
  have H := Pins50.frame G U i F hU hhℓ
  have hi : Column50.Induced (Pins50.free G U) G := Column50.induced G Uᶜ
  refine ⟨ApplyS50.marked H hP hpr hr hcap hi spec hn classes
    (Pins50.bans G U i hU hhℓ (by linarith [F.min])) hκ hk _ hδ ?_ emp,sg⟩
  rw [e]
  linarith only [d,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Space G U i))) hd.le]

end SelectorGraph50

namespace PaperB.Network
variable {V C : Type*} (G : Network V) [Fintype V] [Fintype C]
variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

theorem colouring_of_selector {R P ℓ K κ α b c δ : ℝ} {h m J d : ℕ} (hq : 1 < Fintype.card C)
    (hJ : 0 < J) (hm : 0 < m) (hh : 0 < h) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < δ)
    (F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hℓ : exp ℓ = (d : ℝ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hhℓ : (h:ℝ) ≤ ℓ^2) (reg : ∀ x, (G.nb x).card = d)
    (spec : Centred45.residual G (exp ℓ))
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → W.Nonempty → G.incid W < h * W.card)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ Fintype.card V * log (Fintype.card C))
    (hfloor : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (hP : 1 ≤ P) (hr : AtomBudget50.cap P ≤ R) (hcap : 2 * AtomBudget50.cap R ≤ ℓ)
    (ht : Column50.Cut G (Fintype.card C) R ℓ)
    (classes : ObserveU50.Classes G ℓ)
    (tail : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      ∀ S ⊆ G.nb x \ W, ReduceS50.ordinary (Free45.cut G (W.erase x))
        (Free45.lists G W x i S) P ℓ x)
    (conn : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ i j : G.State C, G.pin U i = G.pin U j → Relation.ReflTransGen (G.move U) i j)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (ha : α ≤ 1/64)
    (hsmall : 800 * κ * c ≤ α) (hbudget : 4 * exp ℓ ^ 2 ≤ m)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (inputs : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ (i : G.State C) f, SelectorGraph50.Tail G U P ℓ κ c α δ i f) :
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
  have hpr : P ≤ R := by unfold AtomBudget50.cap at hr; linarith [Real.add_one_le_exp (4*P)]
  refine G.colouring_of_bulk hq hJ hm hh hb hc hd F hℓ hn hhℓ reg spec hs
    hscale hfloor (hP.trans hpr) hcap ht classes ?_ conn hκ hk ha hsmall hbudget hδ ?_
  · intro W hW sz x hx hw i S hS
    exact ReduceS50.unmarked (Inherit45.frame F hw hhℓ i S) hP hpr hr hcap
      (Column50.induced G (W.erase x)) spec hn classes x (tail W hW sz x hx hw i S hS)
  intro U hU sz i f
  exact SelectorGraph50.target F hU hhℓ hP hr hcap spec hn classes hκ hk hd hδ
    i f (inputs U hU sz i f)

end PaperB.Network
#print axioms SelectorGraph50.target
#print axioms PaperB.Network.colouring_of_selector
