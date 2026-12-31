module
public import Sign66

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}
def spatial_mixing (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (ℓ R T : ℝ) (m J : ℕ) :=
  ∀ [Nonempty (G.State C)] {C₀ J₀ j₀ : ℝ} {κ α c δ : ℝ} {h : ℕ}
    (_hJ : 0 < J) (_hh : 2*ChoicesM50.threshold ℓ ≤ h) (_hc : 0 < c) (_hd : 0 < δ)
    (_hhℓ : (h:ℝ) ≤ ℓ^2)
    (_spec : Centred45.residual G (exp ℓ))
    (_sp : Join66.Spatial G ℓ C₀ J₀ j₀)
    (_conn : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ i j : G.State C, G.pin U i = G.pin U j → Relation.ReflTransGen (G.move U) i j)
    (_hκ : 10000 ≤ κ) (_hk : κ ≤ ℓ) (_ha : α ≤ 1/64)
    (_hsmall : 800 * κ * c ≤ α) (_hbudget : 4 * exp ℓ ^ 2 ≤ m)
    (_hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (_inputs : ∀ U : Finset V, sparseClosed G.nb h Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ (i : G.State C) f, Join66.Inputs G U R T ℓ κ c α δ C₀ J₀ j₀ i f),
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


theorem from_ready66 {G : Network V}
    (reg : ∀ x, (G.nb x).card = d)
    (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (hu : ¬ (Centred45.residual G (exp ℓ) ∧ ¬UpperX50.Upper G ℓ 1024))
    (h : G.ready64 C d m J ℓ K) :
    G.spatial_mixing C ℓ R (T K) m J := by
  intro hG C₀ J₀ j₀ κ α c δ v hJ hh hc hd hhℓ spec sp conn hκ hk ha hsmall hbudget hδ inputs
  have hm : 0 < m :=
    Nat.cast_pos.mp ((by positivity : 0 < 4*exp ℓ^2).trans_le hbudget)
  obtain ⟨⟨⟨⟨hpair,he,k,N,grid,hfail⟩,hs⟩,huni,few⟩,poor⟩ := h
  have F := FrameG50.frame H.off_data H.degree H.pos hr' (weight64 H) H.large reg huni
  have hp := (ChoicesM50.params H.range.data).min
  have ht : 2*m*(J-1) ≤ 4*m*(J-1) := by gcongr; norm_num
  have pins := ChoicesM50.pins H.range.data ((Nat.cast_le.mpr ht).trans H.budget)
  obtain ⟨band,hW⟩ := band64 H
  have hh₁ : CutsC50.Lower G ℓ 1024 := Classical.byContradiction fun hf => hpair ⟨spec,hf⟩
  have cut := TransferC50.cut band.colors (by linarith [band.data.hl]) band.hR.le hh₁
    (first H.pos H.large) H.cap
  exact G.colouring_of_integrated_sums H.range.many hJ hm (by omega : 0 < v)
    (ScaleF50.nonnegative H) hc hd F H.degree H.off_data.size hhℓ reg spec
    (AppliedM50.transfer hs H.budget hh) (ScaleF50.scale H hJ) (ScaleF50.floor H)
    grid (P:=P) le_rfl hp' le_rfl (linear H.pos H.large) few pins cut hW band.wn
    (by linarith [band.big]) band.narrow he.2 he.1 (p₀:=99/100) (k₀:=RangeF50.threshold ℓ)
    (Classical.byContradiction fun hf => hfail ⟨spec,poor,hf⟩) conn hκ hk ha hsmall hbudget hδ
    (fun U hU hsz i f => Join66.stars F hU hhℓ hh₁
      (Classical.byContradiction (fun hn => hu ⟨spec,hn⟩)) sp spec (inputs U hU hsz i f))


def spatial_error (n d : ℕ) (ℓ : ℝ) :=
  fraction_error n d ℓ + (2*(d:ℝ)^3/n + exp (-(n*ℓ/(d:ℝ)^3)))

theorem off_band_spatial
    (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (hm : Even (Fintype.card V*d)) :
    EnsembleY50.uniform d (fun G : Network V =>
      ¬G.spatial_mixing C ℓ R (T K) m J) ≤ spatial_error (Fintype.card V) d ℓ := by
  have h := UnionH50.two (Q:=fun G : Network V =>
      ¬G.ready64 C d m J ℓ K ∨ Centred45.residual G (exp ℓ) ∧ ¬UpperX50.Upper G ℓ 1024)
      d (fun _ h => h)
  refine le_trans (LawM50.mono d ?_) (h.trans
    (add_le_add (probability64 H hm) (UpperX50.probability H.range.data)))
  intro G reg hG
  by_cases h₁ : G.ready64 C d m J ℓ K
  · exact Or.inr (Classical.byContradiction fun h₂ => hG (from_ready66 reg H h₂ h₁))
  exact Or.inl h₁

#print axioms off_band_spatial

end PaperB.Network
