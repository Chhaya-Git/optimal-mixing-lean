module
public import FixedG50

@[expose] public section

/-! Expected number of roots admitting some witness. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace SizeG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

open RootG50 MarkedG50 FixedG50

def cost (n d m t : ℕ) :=
  ((m:ℝ)+1)^2*(EdgesG50.scale m d)^(m+t)/(n:ℝ)^(t-1)

lemma event (g : V) (d m t : ℕ) :
    uniform d (fun G => witness G g m t) ≤
      ∑ k ∈ Finset.range (m+1), uniform d (found k t g) := by
  refine UnionH50.union d _ (fun k => found k t g) ?_
  rintro G ⟨A,hg,ha,ht⟩
  have hh := card_pos.mpr (show A.Nonempty from ⟨g,hg⟩)
  exact ⟨A.card-1,mem_range.mpr (by omega),A,hg,by omega,ht⟩

theorem sum (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V)
    (hf : 4*(m+t) ≤ Fintype.card V*d) (ht : 0 < t) :
    (∑ g : V, uniform d (fun G => witness G g m t)) ≤ cost (Fintype.card V) d m t := by
  refine le_trans (sum_le_sum fun g _ => event g d m t) ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum fun _ h => fixed hd hn hf ht (Nat.le_of_lt_succ (mem_range.mp h))) ?_
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ,one,cost]
  exact le_of_eq (by ring)

end SizeG50
#print axioms SizeG50.sum
