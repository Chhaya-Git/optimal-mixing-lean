module
public import Main98
public import TargetBB50

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Real BoundaryBB50
set_option maxHeartbeats 1800000

/-- The boundary has an ordering with at most q/100 later neighbours.
We also record the slack for exterior bans and palette rounding. -/
theorem boundary99 {V : Type*} [Fintype V] [Nonempty V] {G : Network V}
    {d : ℕ} {q ℓ : ℝ} {U : Finset V}
    (hr : ∀ x, (G.nb x).card = d) (hspec : Centred45.residual G d)
    (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ) (hq : ℓ ≤ q)
    (hload : (d:ℝ)/q ≤ ℓ) (hs : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*ℓ^10)) :
    10^7*ℓ ≤ q ∧ ∀ T ⊆ boundary G U, T.Nonempty →
      ∃ x ∈ T, ((G.nb x ∩ T).card:ℝ) ≤ q/100 := by
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd₀ : 0 < (d:ℝ) := hd.symm ▸ exp_pos _
  have h1 : 1 ≤ ℓ := by linarith only [hl]
  have hl₀ := zero_lt_one.trans_le h1
  have hq₀ := hl₀.trans_le hq
  have hdq := (div_le_iff₀ hq₀).mp hload
  have large : 10^7*ℓ ≤ q := by
    apply le_of_mul_le_mul_left _ hl₀
    have hg := MarginU50.power hl (by decide : 3 ≤ 100)
    rw [← hd] at hg
    linarith only [hdq,hg,mul_le_mul_of_nonneg_right hl (sq_nonneg ℓ),sq_nonneg ℓ]
  have gap : 1600*(d:ℝ) < (q/50)^2 := by
    have hlt : 4000000*ℓ < q := by linarith only [large,hl₀]
    linarith only [hdq,mul_lt_mul_of_pos_right hlt hq₀]
  have siz : (boundary G U).card ≤ Uᶜ.card*d := by
    refine (card_le_card inter_subset_right).trans (card_biUnion_le.trans ?_)
    simp only [hr,sum_const,smul_eq_mul]
    exact le_rfl
  have hbg : (d:ℝ)/Fintype.card V*(boundary G U).card ≤ (q/50)/4 := by
    have sz : ((boundary G U).card:ℝ) ≤ Uᶜ.card*(d:ℝ) := by exact_mod_cast siz
    calc
      _ ≤ (d:ℝ)/Fintype.card V*(Uᶜ.card*(d:ℝ)) :=
        mul_le_mul_of_nonneg_left sz (by positivity)
      _ ≤ (d:ℝ)/Fintype.card V*(Fintype.card V/(2*(d:ℝ)*ℓ^10)*(d:ℝ)) := by gcongr
      _ = (d:ℝ)/(2*ℓ^10) := by field_simp
      _ ≤ ℓ*q/(2*ℓ^10) := div_le_div_of_nonneg_right hdq (by positivity)
      _ ≤ (q/50)/4 := by
        field_simp
        linarith only [hl,le_self_pow₀ h1 (by decide : 9 ≠ 0)]
  refine ⟨large,?_⟩
  intro T hT hne
  obtain ⟨x,hx,hdeg⟩ := peel97_vertex hspec hd₀ (by positivity : 0 < q/50)
    (boundary G U) hbg gap T hT hne
  exact ⟨x,hx,by linarith only [hdeg]⟩

/-- Patch the boundary of a fixed ambient k-colouring from a disjoint reserve.
The resulting state is common to every start with the same exterior. -/
theorem target99 {V C : Type*} [Fintype V] [Nonempty V] [Fintype C]
    {G : Network V} {d h k : ℕ} {ℓ : ℝ} {U : Finset V}
    (hr : ∀ x, (G.nb x).card = d) (hspec : Centred45.residual G d)
    (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ) (hq : ℓ ≤ (Fintype.card C:ℝ))
    (hload : (d:ℝ)/Fintype.card C ≤ ℓ) (hk : 100*k ≤ 72*Fintype.card C)
    (ht : Nonempty (G.State (Fin k)))
    (hs : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*ℓ^10))
    (hc : Flags.Secant.Adaptive.sparseClosed G.nb h Uᶜ) (hh : (h:ℝ) ≤ ℓ)
    (s : G.State C) : ∃ (A : Finset C) (t : G.State C),
      A.card ≤ 74*Fintype.card C/100 ∧ (∀ x ∈ U, t.val x ∈ A) ∧
      G.pin U s = G.pin U t := by
  obtain ⟨large,vertex⟩ := boundary99 hr hspec hd hl hq hload hs
  obtain ⟨w⟩ := ht
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card C by rw [Fintype.card_fin]; omega)
  let t : G.State C := ⟨fun x => e (w.val x),
    fun x y hy he => w.property x y hy (e.injective he)⟩
  let A := univ.image e
  have ha : A.card = k := by
    rw [show A = univ.image e from rfl,card_image_of_injective _ e.injective,
      card_univ,Fintype.card_fin]
  have ht' : ∀ x, t.val x ∈ A := fun x => mem_image_of_mem e (mem_univ (w.val x))
  obtain ⟨B,hB,_,hsize⟩ := exists_subsuperset_card_eq (subset_univ A)
    (show A.card ≤ 74*Fintype.card C/100 by omega) (by rw [card_univ]; omega)
  have reserve : 2*Fintype.card C ≤ 100*(B \ A).card+100 := by
    rw [card_sdiff_of_subset hB]
    omega
  let _ : Nonempty C := ⟨s.val (Classical.ofNonempty)⟩
  have greedy : ∃ σ : V → C, PartialZ50.proper G (boundary G U) σ ∧
      ∀ x ∈ boundary G U, σ x ∈ PartialZ50.legal G Uᶜ s.val (B \ A) x := by
    apply PartialZ50.greedy
    intro T hT hn
    obtain ⟨x,hx,hdeg⟩ := vertex T hT hn
    refine ⟨x,hx,(Nat.cast_lt (α:=ℝ)).mp ?_⟩
    have hu := hc x (notMem_compl.mpr (mem_inter.mp (hT hx)).1)
    have hw : 2*Fintype.card C ≤
        100*((PartialZ50.legal G Uᶜ s.val (B \ A) x).card+h)+100 := by
      have := PartialZ50.card G Uᶜ s.val (B \ A) x
      omega
    have hv : 2*(Fintype.card C:ℝ) ≤
        100*((PartialZ50.legal G Uᶜ s.val (B \ A) x).card+(h:ℝ))+100 :=
      by exact_mod_cast hw
    linarith only [hdeg,hv,large,hl,hh]
  obtain ⟨σ,hσ,hL⟩ := greedy
  let τ := SetBB50.patch (boundary G U) t σ
  have ho : ∀ x ∈ U, ∀ y ∈ G.nb x, y ∉ U → s.val y ≠ τ x := by
    intro x hx y hy hn
    have hu := on_boundary hx hy hn
    rw [show τ x = σ x from ite_eq_left hu]
    exact (PartialZ50.mem.mp (hL x hu)).2 y hy (mem_compl.mpr hn)
  let a : G.State C := ⟨SetBB50.patch U s τ,
    SetBB50.proper (TargetBB50.mixed ht' hσ hL) ho⟩
  refine ⟨B,a,hsize.le,?_,G.pin_eq.mpr (fun x hx => (ite_eq_right hx).symm)⟩
  intro x hx
  rw [show a.val x = τ x from ite_eq_left hx]
  by_cases he : x ∈ boundary G U
  · rw [show τ x = σ x from ite_eq_left he]
    exact (mem_sdiff.mp (PartialZ50.mem.mp (hL x he)).1).1
  rw [show τ x = t.val x from ite_eq_right he]
  exact hB (ht' x)

end PaperB.Clear97
#print axioms PaperB.Clear97.boundary99
#print axioms PaperB.Clear97.target99
