module
public import Budget52

@[expose] public section

noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Rates49
namespace Lift52
set_option maxHeartbeats 1300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
open Cells51 Moves49

open Moment50 Pins50 Transport50 PaperB.Fibres Flags.Secant.Adaptive

def price (ℓ κ : ℝ) := 10 * √(exp ℓ) * (1/(κ*ℓ))

def Risk (G : Network V) (U : Finset V) (ℓ κ c α δ : ℝ) (i : G.State C) (f : G.State C → ℝ) :=
  let g := pull U i f
  let n := (Fintype.card (Space G U i):ℝ)
  energy (κ*ℓ) g = 2*n → Forms50.second (κ*ℓ) g ≤ n*δ →
    Graph49.empirical (κ*ℓ) ℓ g ≤ 1/8 * energy (κ*ℓ) g ∧
    Budget g (κ*ℓ) c α δ (price ℓ κ) (weights G U (Fintype.card C) ℓ)

theorem tail {U : Finset V} {K ℓ κ c α δ : ℝ} {h : ℕ}
    (F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hU : sparseClosed G.nb h Uᶜ) (hhℓ : (h:ℝ) ≤ ℓ^2)
    (hκ : 10000 ≤ κ) (hs : Centred45.residual G (exp ℓ))
    (i : G.State C) (f : G.State C → ℝ) (d : Risk G U ℓ κ c α δ i f) :
    Applied50.Tail G U ℓ κ c α δ i f := by
  intro e h₂
  obtain ⟨emp,q⟩ := d e h₂
  let g := pull U i f
  have h₁ := Pins50.frame G U i F hU hhℓ
  have hw := Bound50.actual h₁ (Pins50.sub G U)
  have ht := Bound50.square h₁ hκ (Bound50.one _) g
  have hu : 0 < κ*ℓ := mul_pos (by linarith) (by linarith [F.min])
  have he : Forms50.second (κ*ℓ) g ≤ δ / 2 * energy (κ*ℓ) g := by
    exact le_trans h₂ (by rw [show energy (κ*ℓ) g = _ from e]; exact le_of_eq (by ring))
  have hc := Cells51.crude (exp_pos _).le hs U hu g
  exact ⟨emp, sign _ hw.nn ht he (by unfold price; linarith only [hc]) q⟩

end Lift52

open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
namespace PaperB.Network
variable {V C : Type*} (G : Network V) [Fintype V] [Fintype C]
variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

theorem colouring_of_backgrounds {ℓ K κ α b c δ : ℝ} {h m J d : ℕ} (hq : 1 < Fintype.card C)
    (hJ : 0 < J) (hm : 0 < m) (hh : 0 < h) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < δ)
    (F : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hℓ : exp ℓ = (d : ℝ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hhℓ : (h:ℝ) ≤ ℓ^2) (reg : ∀ x, (G.nb x).card = d)
    (spec : Centred45.residual G (exp ℓ))
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → W.Nonempty → G.incid W < h * W.card)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ Fintype.card V * log (Fintype.card C))
    (hfloor : exp (-b) ≤ (1/2)^d / Fintype.card C)
    (tail : ∀ W : Finset V, sparseClosed G.nb h W → W.card ≤ 2*m*(J-1) →
      ∀ x ∈ W, sparseClosed G.nb h (W.erase x) → ∀ i : G.State C,
      ∀ S ⊆ G.nb x \ W, Stationary45.empirical (Free45.cut G (W.erase x))
        (Free45.lists G W x i S) ℓ)
    (conn : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ i j : G.State C, G.pin U i = G.pin U j → Relation.ReflTransGen (G.move U) i j)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ^4) (ha : α ≤ 1/64)
    (hsmall : 800 * κ * c ≤ α) (hbudget : 4 * exp ℓ ^ 2 ≤ m)
    (inputs : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ (i : G.State C) f, Lift52.Risk G U ℓ κ c α δ i f) :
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
  refine G.colouring_with_spectral_penalty hq hJ hm hh hb hc hd F hℓ hn hhℓ reg spec hs
    hscale hfloor tail conn hκ hk ha hsmall hbudget ?_
  intro U hU sz i f
  exact Lift52.tail F hU hhℓ hκ spec i f (inputs U hU sz i f)

end PaperB.Network
#print axioms Lift52.sign
#print axioms PaperB.Network.colouring_of_backgrounds
