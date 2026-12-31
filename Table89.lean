module
public import Profile89
public import Coarse89

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real HistBE50 ModeBE50
variable {V I α : Type*} [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq α] [Fintype α]
    (G : Network V) (d : ℕ) (τ : V → I) (z : V)

/-- Directed stub counts in the entire source class of z. -/
def tableRow (i : I) : ℕ :=
  ∑ x ∈ sourceClass τ z, ∑ y ∈ G.nb x, if i = τ y then 1 else 0

abbrev Positions (d : ℕ) (τ : V → I) (z : V) := ↥(sourceClass τ z) × Fin d

theorem table_total (reg : ∀ z, (G.nb z).card = d) :
    ∑ i, tableRow G τ z i = Fintype.card (Positions d τ z) := by
  unfold tableRow
  rw [sum_comm]
  simp only [Positions, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  calc
    _ = ∑ x ∈ sourceClass τ z, d := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp [reg]
    _ = _ := by simp

omit [Fintype I] in
theorem table_empirical (i : I) :
    empirical (tableRow G τ z) (Fintype.card (Positions d τ z)) i =
      rowMean G d τ z (fun y => if i = τ y then 1 else 0) := by
  simp [empirical,tableRow,Positions,rowMean,div_div]

omit [Fintype α] in
theorem table_projection (proj : I → α × Bool) (a : α × Bool) :
    coarseLaw (empirical (tableRow G τ z) (Fintype.card (Positions d τ z))) proj a =
      rowMean G d τ z (fun y => if proj (τ y) = a then 1 else 0) := by
  unfold coarseLaw
  let S := univ.filter fun i => proj i = a
  trans ∑ i ∈ S, rowMean G d τ z (fun y => if i = τ y then 1 else 0)
  · unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rw [table_empirical]
    by_cases h : proj i = a <;> simp [h]
  rw [mean_sum]
  apply mean_congr
  intro x _ y _
  simp [S]

def observe (t : α × Bool × Bool) := (t.1,t.2.1)

theorem table_marked (c : V → α) (F Y : Finset V) :
    let t := profile c F Y
    coarseLaw (empirical (tableRow G t z) (Fintype.card (Positions d t z))) observe =
      markedProb (labelMass G d t c z) (flexMass G d t c F z) := by
  intro t
  funext a
  rw [table_projection]
  rcases a with ⟨i,b⟩
  cases b
  · change _ = labelMass G d t c z i - flexMass G d t c F z i
    have sub (f g : V → ℝ) : rowMean G d t z f - rowMean G d t z g =
        rowMean G d t z (fun y => f y - g y) := by
      simp only [rowMean,sum_sub_distrib,sub_div]
    unfold labelMass flexMass
    rw [sub]
    apply mean_congr
    intro x _ y _
    by_cases h : y ∈ F <;> simp [t,observe,profile,h,eq_comm]
  · change _ = flexMass G d t c F z i
    unfold flexMass
    apply mean_congr
    intro x _ y _
    by_cases h : y ∈ F <;> simp [t,observe,profile,h,eq_comm]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.table_total
#print axioms PaperB.Penalty87.table_marked
