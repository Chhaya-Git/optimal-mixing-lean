module
public import MatrixA50

@[expose] public section

/-! The table is symmetric, has zero diagonal and has the prescribed total. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 RowsO50 GraphY50 EdgesT50
namespace ProfileA50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {X : Finset (Network V)} {σ : V → C} {i j : C} {d n k t m : ℕ} {ℓ β p s : ℝ} {r : Rows V C d}
open PoolA50 CountA50 MatrixA50

def freq (D : Table C) (i : C) := ∑ j, D i j

structure Profile (D : Table C) (m : ℕ) : Prop where
  sym : ∀ i j, D i j = D j i
  zero : ∀ i, D i i = 0
  total : ∑ i, freq D i = 2*m

theorem valid (h : ∀ G ∈ X, G.proper σ) (hm : Fintype.card V*d = 2*m)
    (hr : r ∈ arrays X σ d) : Profile (matrix σ r) m := by
  obtain ⟨o⟩ := occurs.mp hr
  refine ⟨symmetric o,PoolA50.diagonal h o,?_⟩
  simp only [freq,marginal,MatrixA50.total,hm]

variable {D : Table C}

lemma le (H : Profile D m) (i j : C) : D i j ≤ 2*m := by
  rw [← H.total]
  exact le_trans (single_le_sum (f:=D i) (fun _ _ => Nat.zero_le _) (mem_univ j))
    (single_le_sum (f:=freq D) (fun _ _ => Nat.zero_le _) (mem_univ i))

def options (C : Type*) [Fintype C] (m : ℕ) : Finset (Table C) :=
  Fintype.piFinset fun _ : C => Fintype.piFinset fun _ : C => Finset.range (2*m+1)

lemma mem (H : Profile D m) : D ∈ options C m :=
  Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mpr
    (fun j => mem_range.mpr (Nat.lt_succ_of_le (le H i j))))

lemma size (C : Type*) [Fintype C] (m : ℕ) :
    (options C m).card = (2*m+1)^(Fintype.card C)^2 := by
  simp only [options,Fintype.card_piFinset,card_range,prod_const,card_univ,← pow_mul,pow_two]

end ProfileA50
#print axioms ProfileA50.valid
#print axioms ProfileA50.size
