module
public import Main149

@[expose] public section

/-! A single starting colouring and a single event witness the
failure of total variation mixing at every time. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

theorem trapped150 {V : Type} [Fintype V] [Nonempty V] {G : Network V} {q : ℕ}
    (hq : 2 ≤ q) (h : components140 G q) :
    ∃ x : G.State (Fin q), ∃ A : Finset (G.State (Fin q)), ∀ k : ℕ,
      1 - 1 / (q.factorial:ℝ) ≤
        G.heat^[k] (flag139 A) x - ∑ t ∈ A, G.uniform t := by
  obtain ⟨S,hS,hsep⟩ := h
  have hq' : 0 < q.factorial :=
    lt_of_lt_of_le (by decide : 0 < Nat.factorial 2) (Nat.factorial_le hq)
  have hs : S.Nonempty := card_pos.mp (hS.symm ▸ hq')
  let : Nonempty (G.State (Fin q)) := ⟨hs.choose⟩
  let A := fun x : G.State (Fin q) => univ.filter (Relation.ReflTransGen (G.move univ) x)
  have hd : (S : Set (G.State (Fin q))).PairwiseDisjoint A := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun z hz hz' => hxy ?_
    exact (hsep x hx y hy
      ((mem_filter.mp hz).2.trans (ReachBB50.back (mem_filter.mp hz').2))).symm
  have hu : (∑ x ∈ S, ∑ t ∈ A x, G.uniform t) ≤ 1 := by
    rw [← sum_biUnion hd]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun t _ _ => (G.uniform_pos t).le)).trans_eq G.uniform_sum
  have hl : ∃ x ∈ S, (∑ t ∈ A x, G.uniform t) ≤ 1 / (q.factorial:ℝ) := by
    by_contra! hbad
    have hb : (∑ _x ∈ S, 1 / (q.factorial:ℝ)) < 1 :=
      (sum_lt_sum_of_nonempty hs hbad).trans_le hu
    rw [sum_const,nsmul_eq_mul,hS,mul_one_div,div_self (Nat.cast_pos.mpr hq').ne'] at hb
    exact lt_irrefl _ hb
  obtain ⟨x,_,hx⟩ := hl
  refine ⟨x,A x,fun k => ?_⟩
  have hi : G.heat^[k] (flag139 (A x)) = flag139 (A x) :=
    reachable_fixed139 Fintype.card_pos k x
  have hx' : x ∈ A x := mem_filter.mpr ⟨mem_univ _,.refl⟩
  rw [hi,flag139,ite_eq_left hx']
  exact sub_le_sub_left hx 1

end PaperB.Overlap107
#print axioms PaperB.Overlap107.trapped150
