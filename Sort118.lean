module
public import Exact118
public import Cross117

@[expose] public section

/-! Choose one representative of each allowed unordered pair. No order structure is imposed on the colours. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {N : C → Finset C}

/-- A choice of indices fixes an orientation of each unordered type. -/
abbrev reps118 (N : C → Finset C) :=
  {p : C × C // p.2 ∈ N p.1 ∧ Fintype.equivFin C p.1 < Fintype.equivFin C p.2}

def label118 (N : C → Finset C) : reps118 N × Bool ↪ C × C where
  toFun p := if p.2 then p.1.val.swap else p.1.val
  inj' := by
    rintro ⟨⟨⟨a,b⟩,ha,hab⟩,u⟩ ⟨⟨⟨c,e⟩,hc,hce⟩,v⟩
    dsimp only at hab hce
    cases u <;> cases v <;> intro h <;> simp only [Bool.false_eq_true,ite_false,ite_true,
      Prod.swap_prod_mk,Prod.mk.injEq] at h
    all_goals
      obtain ⟨rfl,rfl⟩ := h
      first | rfl | exact (lt_asymm hab hce).elim

theorem label_swap118 (b : reps118 N) (u : Bool) :
    (label118 N (b,u)).swap = label118 N (b,!u) := by
  rcases b with ⟨⟨i,j⟩,h⟩
  cases u <;> rfl

theorem label_range118 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (hn : ∀ i, i ∉ N i) {i j : C} (h : j ∈ N i) :
    (i,j) ∈ Set.range (label118 N) := by
  have hne : Fintype.equivFin C i ≠ Fintype.equivFin C j := by
    intro he
    have hi := (Fintype.equivFin C).injective he
    subst j
    exact hn _ h
  rcases hne.lt_or_gt with hu|hv
  · exact ⟨(⟨(i,j),h,hu⟩,false),rfl⟩
  exact ⟨(⟨(j,i),(hs i j).mp h,hv⟩,true),rfl⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.label_swap118
#print axioms PaperB.Overlap107.label_range118
