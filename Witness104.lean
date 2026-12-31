module
public import Paths104
public import Marginal99

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Real

/-- A colour not excluded by the prescribed neighbours is realised in
the given fibre. Clear it on the free sites, then paint x. -/
theorem witness104 {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {U : Finset V} {d h : ℕ} (hg : ready99 d G)
    (hq : RangeF50.Range (Fintype.card V) d (Fintype.card C) (log d))
    (ha : ActiveZ50.Active G C (log d))
    (hc : Flags.Secant.Adaptive.sparseClosed G.nb h Uᶜ)
    (hk : h+4 ≤ RangeF50.threshold (Real.log d))
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(Real.log d)^10))
    (s : G.State C) (x : V) (hx : x ∈ U) (i : C)
    (hi : ∀ y ∈ G.nb x, y ∉ U → i ≠ s.val y) :
    ∃ a : G.State C, G.pin U s = G.pin U a ∧ a.val x = i := by
  let _ : Nonempty V := ⟨x⟩
  have hr := hg.2.2.2.1
  have hs := hg.1.2.2.2.2
  have P : HypBA50.Conditions G C d (log d) := ⟨hq,hr,hs,hg.1.2.1,ha⟩
  have hlarge : log (d:ℝ) ≤ Fintype.card C := by linarith only [hq.large,hq.data.hℓ]
  obtain ⟨A,w,hA,ht,hf⟩ := target99 hr hs hq.data.log.symm hq.data.min
    hlarge hq.ratio (reserve104 hq) hg.2.2.1 hw hc (threshold99 hq.data.min hk) s
  have st : StageBB50.Stage U U A univ s w := by
    refine ⟨Subset.refl _,subset_univ _,?_,?_,fun _ _ => mem_univ _,ht,
      G.pin_eq.mp hf, fun _ hy hn => False.elim (hn hy)⟩
    · rw [card_univ]
      omega
    have hu : (U.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
    rw [WindowZ50.shrink,card_univ]
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (Fintype.card C))]
  obtain ⟨t,_,ho,hclear⟩ := StageBB50.clear st P hc hk i
  have hoff (y : V) (hy : y ∉ U) : t.val y = s.val y :=
    (ho y hy).trans (G.pin_eq.mp hf y hy).symm
  have legal : i ∈ G.legal x t := by
    refine (G.allowed _ _ _).mpr ?_
    intro y hy
    by_cases hu : y ∈ U
    · exact (mem_erase.mp (hclear y hu)).1.symm
    rw [hoff y hu]
    exact hi y hy hu
  refine ⟨G.paint x t i,G.pin_eq.mpr ?_,G.paint_at legal⟩
  intro y hy
  have hne : y ≠ x := fun he => hy (he.symm ▸ hx)
  rw [G.paint_off _ _ hne,hoff y hy]

end PaperB.Clear97
#print axioms PaperB.Clear97.witness104
