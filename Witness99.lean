module
public import Restore99

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset

/-- A colour not excluded by the prescribed neighbours is realised in
the given fibre. Clear it on the free sites, then paint x. -/
theorem witness99 {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {U : Finset V} {d h : ℕ} (hg : ready99 d G)
    (hq : Penalty87.eligible d (Real.log d) (Fintype.card C))
    (hc : Flags.Secant.Adaptive.sparseClosed G.nb h Uᶜ)
    (hk : h+4 ≤ RangeF50.threshold (Real.log d))
    (hw : (Uᶜ.card:ℝ) ≤ Fintype.card V/(2*(d:ℝ)*(Real.log d)^10))
    (s : G.State C) (x : V) (hx : x ∈ U) (i : C)
    (hi : ∀ y ∈ G.nb x, y ∉ U → i ≠ s.val y) :
    ∃ a : G.State C, G.pin U s = G.pin U a ∧ a.val x = i := by
  let _ : Nonempty V := ⟨x⟩
  have hm : 0 < 74*Fintype.card C/100 := by
    have := hq.1
    omega
  obtain ⟨t,_,hoff,hclear⟩ := canClear99 hg hq hc hk hw U univ 0 s
    (Subset.refl _) hm (by simp) (by rw [Nat.sub_zero,mul_comm])
    (fun _ _ => mem_univ _) (fun _ hy hn => (hn hy).elim) i (mem_univ _)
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
#print axioms PaperB.Clear97.witness99
