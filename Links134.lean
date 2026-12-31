module
public import Transition134

@[expose] public section

/-! The two-colouring transition is an exact product after reindexing
directed labels by their first and second coordinates. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Matrix
set_option maxHeartbeats 1700000
variable {q : ℕ}

def split_link134 (q : ℕ) :
    {e : Cell q × Cell q // e.2 ∈ twoN117 e.1} ≃
      {a : Cell q // a.2 ∈ oneN117 a.1} × {b : Cell q // b.2 ∈ oneN117 b.1} where
  toFun e := (⟨(e.val.1.1,e.val.2.1), (mem_product.mp e.property).1⟩,
    ⟨(e.val.1.2,e.val.2.2), (mem_product.mp e.property).2⟩)
  invFun p := ⟨((p.1.val.1,p.2.val.1),(p.1.val.2,p.2.val.2)),
    mem_product.mpr ⟨p.1.property,p.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def one_edge_equiv134 (q : ℕ) :
    oriented134 (@oneN117 q) ≃ {a : Cell q // a.2 ∈ oneN117 a.1} :=
  edge_equiv134 one_sym117 (fun i h => (one_mem117 i i).mp h rfl)

def two_edge_equiv134 (q : ℕ) :
    oriented134 (@twoN117 q) ≃ {e : Cell q × Cell q // e.2 ∈ twoN117 e.1} :=
  edge_equiv134 two_sym117 (fun i h => ((two_mem117 i i).mp h).1 rfl)

def link_equiv134 (q : ℕ) :
    oriented134 (@twoN117 q) ≃ oriented134 (@oneN117 q) × oriented134 (@oneN117 q) :=
  ((two_edge_equiv134 q).trans (split_link134 q)).trans
    (Equiv.prodCongr (one_edge_equiv134 q).symm (one_edge_equiv134 q).symm)

theorem link_fst134 (i : oriented134 (@twoN117 q)) :
    edge134 oneN117 ((link_equiv134 q) i).1 =
      ((edge134 twoN117 i).1.1,(edge134 twoN117 i).2.1) :=
  congrArg Subtype.val ((one_edge_equiv134 q).apply_symm_apply
    ((split_link134 q) (two_edge_equiv134 q i)).1)

theorem link_snd134 (i : oriented134 (@twoN117 q)) :
    edge134 oneN117 ((link_equiv134 q) i).2 =
      ((edge134 twoN117 i).1.2,(edge134 twoN117 i).2.2) :=
  congrArg Subtype.val ((one_edge_equiv134 q).apply_symm_apply
    ((split_link134 q) (two_edge_equiv134 q i)).2)

theorem one_link134 (θ : ℝ) (i j : oriented134 (@oneN117 q)) :
    transfer134 oneN117 (jump116 θ) i j =
      trans116 q θ (edge134 oneN117 i) (edge134 oneN117 j) := by
  have hi := ((one_mem117 _ _).mp (edge_allowed134 one_sym117 i)).symm
  have hj := (one_mem117 _ _).mp (edge_allowed134 one_sym117 j)
  by_cases he : (edge134 oneN117 i).2 = (edge134 oneN117 j).1
  · rw [transfer134, trans116, Matrix.of_apply, Matrix.of_apply,
      ite_eq_left he, ite_eq_left ⟨hi,he.symm,by rw [he]; exact hj⟩]
  rw [transfer134, trans116, Matrix.of_apply, Matrix.of_apply,
    ite_eq_right he, ite_eq_right (fun h => he h.2.1.symm)]

theorem pair_link134 (θ : ℝ) (i j : oriented134 (@twoN117 q)) :
    transfer134 twoN117 (pairJump117 θ) i j =
      transfer134 oneN117 (jump116 θ) (link_equiv134 q i).1 (link_equiv134 q j).1 *
      transfer134 oneN117 (jump116 θ) (link_equiv134 q i).2 (link_equiv134 q j).2 := by
  simp only [transfer134, Matrix.of_apply, link_fst134, link_snd134, pairJump117]
  rw [Prod.ext_iff]
  split_ifs <;> simp_all

end PaperB.Overlap107
#print axioms PaperB.Overlap107.link_equiv134
#print axioms PaperB.Overlap107.link_fst134
#print axioms PaperB.Overlap107.link_snd134
#print axioms PaperB.Overlap107.one_link134
#print axioms PaperB.Overlap107.pair_link134
