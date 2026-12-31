module
public import Read92
public import Release90

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Real Finset Penalty87 BitsT50 EdgesT50
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

def tests (c : V → α) (blank : α) (Y : Finset V) :=
  (Y ×ˢ (univ : Finset α)).filter fun k => k.2 ∈ required c blank k.1

omit [Fintype V] in
theorem sum_tests (c : V → α) (blank : α) (Y : Finset V) (g : V × α → ℝ) :
    (∑ k ∈ tests c blank Y, g k) = ∑ x ∈ Y, ∑ i ∈ required c blank x, g (x,i) := by
  rw [tests, sum_filter, sum_product]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter,show univ.filter (fun i => i ∈ required c blank x) =
    required c blank x by ext; simp]

omit [Fintype V] in
theorem required_ne {c : V → α} {blank : α} {x : V} {i : α}
    (hi : i ∈ required c blank x) : c x ≠ i :=
  (mem_erase.mp hi).1.symm

/-- An exponential bound for simultaneous low counts at all centres of Y.
Each test depends only on the potential edges from the centre to one
colour class. Each Bernoulli coordinate can affect only two tests. -/
theorem graph_tail (c : V → α) (blank : α) (Y : Finset V)
    (X : V × α → Sample V → ℝ) (P : Sample V → Prop)
    {p L A : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (skip : ∀ k e, e ∉ HolesT50.holes c univ k → FinnerT50.skip e (X k))
    (bits : ∀ k s, X k s = 0 ∨ X k s = 1)
    (low : ∀ s, P s → ∀ x ∈ Y, ∑ i ∈ required c blank x, X (x,i) s ≤ L)
    (high : ∀ s, ∀ x ∈ Y, A ≤ ∑ i ∈ required c blank x,
      mean p (keys (univ : Finset V)).toList (X (x,i)) s) :
    ExposeT50.prob p P ≤ exp ((Y.card:ℝ) * (L/2 - A/4)) := by
  let J := tests c blank Y
  let l := (keys (univ : Finset V)).toList
  have two : FinnerT50.Two J l X := by
    intro e he
    obtain ⟨i,j,ht⟩ := HolesT50.sparse c univ J e he
    exact ⟨i,j,fun k hk hi hj => skip k e (ht k hk hi hj)⟩
  have hlow (s) (hs : P s) : ∑ k ∈ J, X k s ≤ Y.card * L := by
    unfold J
    rw [sum_tests,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (low s hs)
  let s : Sample V := fun _ => false
  have hmean : Y.card * A ≤ ∑ k ∈ J, mean p l (X k) s := by
    unfold J
    rw [sum_tests,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (high s)
  refine (read_two_tail J X P hp hp' two (fun k _ => bits k) hlow s hmean).trans_eq ?_
  congr 1
  ring

end PaperB.Tables92
#print axioms PaperB.Tables92.graph_tail
