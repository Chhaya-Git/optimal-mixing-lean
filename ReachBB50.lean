module
public import Active50Replay

@[expose] public section

/-! A proper target can be reached on a set admitting a deletion order against old blockers. Every single-site path is reversible. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
open Flags.Secant.Adaptive Relation
namespace ReachBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
omit [Fintype V]

lemma move (hx : x ∈ U) (h : ∀ y, y ≠ x → s.val y = t.val y) :
    G.move U s t := by
  have ht : t.val x ∈ G.legal x s := by
    apply (G.allowed _ _ _).mpr
    intro y hy
    have hn : y ≠ x := by rintro rfl; exact G.loopless _ hy
    rw [h y hn]
    exact t.property x y hy
  refine ⟨x,hx,t.val x,ht,Subtype.ext ?_⟩
  funext y
  by_cases he : y = x
  · subst y; exact G.paint_at ht
  rw [G.paint_off _ _ he,h y he]

lemma reverse_move (h : G.move U s t) : G.move U t s := by
  obtain ⟨x,hx,i,_,rfl⟩ := h
  exact move hx fun y hy => G.paint_off s i hy

theorem back (p : ReflTransGen (G.move U) s t) :
    ReflTransGen (G.move U) t s := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact .head (reverse_move h) ih

theorem path (hy : Y ⊆ U)
    (ho : ∀ x ∉ Y, s.val x = t.val x)
    (first : ∀ T ⊆ Y, T.Nonempty → ∃ x ∈ T, ∀ y ∈ G.nb x, y ∈ T → s.val y ≠ t.val x) :
    ReflTransGen (G.move U) s t := by
  induction Y using Finset.strongInductionOn generalizing s with
  | _ Y ih =>
    by_cases hn : Y.Nonempty
    · obtain ⟨x,hx,hf⟩ := first _ (Subset.refl _) hn
      have hl : t.val x ∈ G.legal x s := by
        apply (G.allowed _ _ _).mpr
        intro y hz
        by_cases he : y ∈ Y
        · exact (hf y hz he).symm
        rw [ho y he]
        exact t.property x y hz
      refine ReflTransGen.head (b:=G.paint x s (t.val x)) ⟨x,hy hx,_,hl,rfl⟩ ?_
      refine ih _ (erase_ssubset hx) ((erase_subset _ _).trans hy) ?_ ?_
      · intro y he
        by_cases hu : y = x
        · subst y; exact G.paint_at hl
        rw [G.paint_off _ _ hu,ho y (fun h => he (mem_erase.mpr ⟨hu,h⟩))]
      intro T ht hT
      obtain ⟨a,ha,hb⟩ := first T (ht.trans (erase_subset _ _)) hT
      refine ⟨a,ha,?_⟩
      intro z hz h
      rw [G.paint_off _ _ (mem_erase.mp (ht h)).1]
      exact hb z hz h
    have he : s = t := Subtype.ext (funext fun x => ho x (fun hx => hn ⟨x,hx⟩))
    rw [he]

end ReachBB50
#print axioms ReachBB50.path
#print axioms ReachBB50.back
