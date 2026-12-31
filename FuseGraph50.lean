module
public import FuseSign50

@[expose] public section

/-! Entropy and pointwise mixing under graph, exposure and local
star conditions. Both empirical inputs follow in this file. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
set_option maxHeartbeats 2000000
namespace PaperB.Network
variable {V C : Type*} (G : Network V) [Fintype V] [Fintype C]
variable [Nonempty V] [Nonempty C] [Nonempty (G.State C)]

theorem colouring_of_exposure_and_stars {p₀ B₀ R P ℓ W₀ T K κ α b c δ : ℝ} {h m J d k₀ k N : ℕ} (hq : 1 < Fintype.card C)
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
  have D : RegularB50.geometry G ℓ (2*m*(J-1)) := by
    refine ⟨F.min,F.deg,?_,triangles,pins⟩
    intro v
    rw [← Finset.card_pos,reg]
    exact Nat.cast_pos.mp (hℓ ▸ exp_pos ℓ : (0:ℝ) < d)
  have hpr : P ≤ R := by unfold AtomBudget50.cap at hr; linarith [Real.add_one_le_exp (4*P)]
  have hR := hP.trans hpr
  have hB : 0 < B₀ := by simpa using (lt_div_iff₀ F.pos).mp grid.schedule.pos
  have hc₀ : 2 * AtomBudget50.cap P ≤ ℓ := by
    unfold AtomBudget50.cap at hcap ⊢
    refine le_trans ?_ hcap
    gcongr
  have h1 : 1 ≤ ℓ := by linarith [F.min]
  refine G.colouring_with_spectral_penalty hq hJ hm hh hb hc hd F hℓ hn hhℓ reg spec hs
    hscale hfloor ?_ conn hκ (hk.trans (le_self_pow₀ h1 (by decide : 4 ≠ 0))) ha hsmall hbudget ?_
  · intro W hW sz x hx hw₁ i S hS
    have M : BulkB50.Hyp (Free45.cut G (W.erase x)) G (Free45.lists G W x i S) P R ℓ W₀ T K :=
      ⟨Inherit45.frame F hw₁ hhℓ i S,hn,hP,hr,hcap,Column50.induced G (W.erase x),
        classes,spec,hw,hw',hT,ht',cover⟩
    obtain ⟨g,he⟩ := ordinary W hW sz x hx hw₁ i S hS
    have a₀ := FixedD50.unmarked M.frame hn he
    have a₁ := ApplyD50.unmarked M.frame hn grid g a₀
    have a₂ := ApplyG50.unmarked M.frame M.induced spec hn
      (by positivity : 0 ≤ 6*B₀) hb₀ hc₀ x a₁
    have a := ReduceB50.unmarked M (PinnedB50.ordinary D W sz x i S hS) a₂
    have hi := Column50.induced G (W.erase x)
    have H := Inherit45.frame F hw₁ hhℓ i S
    have a' := ReduceS50.unmarked H hP hpr hr hcap hi spec hn classes x a
    have u := ReduceU50.unmarked H hR hcap hi spec hn classes x a'
    have j := BudgetFlow50.unmarked H hR hcap hi ht u x
    exact Flow50.unmarked H hi.1 spec hn x j
  intro U hU sz i f
  obtain ⟨g,he⟩ := marked U hU sz i
  have sign := FuseSign50.target F D sz hU hhℓ hP hr hcap spec hn hw hw' hT ht' cover classes
    hκ hk hd hδ i f grid hb₀ g he (inputs U hU sz i f)
  have b₀ := ExposureGraph50.target F hU hhℓ i g he hn hκ hk hd hδ f sign
  have b' := GridGraph50.target F hU hhℓ grid hn hκ hk hd hδ i f b₀
  have b₁ := ReciprocalGraph50.target F hU hhℓ
    (by positivity : 0 ≤ 6*B₀) hb₀ hc₀ spec hn hκ hk hd hδ i f b'
  have b₂ := BalanceGraph50.target F D sz hU hhℓ hP hr hcap spec hn hw hw' hT ht' cover classes
    hκ hk hd hδ i f b₁
  have b₃ := SelectorGraph50.target F hU hhℓ hP hr hcap spec hn classes hκ hk hd hδ i f b₂
  have b₄ := UsageGraph50.target F hU hhℓ hR hcap spec hn classes hκ hk hd hδ i f b₃
  have b₅ := Columns50.target F hU hhℓ hR hcap ht i f b₄
  exact Mixing50.target F hU hhℓ hn spec hκ hk hd hδ i f b₅

end PaperB.Network
#print axioms PaperB.Network.colouring_of_exposure_and_stars
