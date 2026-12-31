module
public import Defs144

@[expose] public section

/-! Each legal colour either coincides with the current colour or is absent
from the vertex and all of its neighbours. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Flags Flags.Secant
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V] {G : Network V} {q d : ℕ} {B : ℝ}

theorem extra_bound144 (hb : 0 ≤ B) (hc : cover144 G d q B) (i : Fin q)
    (s : G.State (Fin q)) :
    ((extra144 G (block144 i s)).card : ℝ) ≤ B + Fintype.card V * short144 d i s := by
  unfold short144
  split
  · rw [mul_one]
    exact (Nat.cast_le.mpr (card_le_univ _)).trans (le_add_of_nonneg_left hb)
  next hs =>
    rw [mul_zero,add_zero]
    apply hc _ _ (le_of_not_gt hs)
    intro y hy z hz hz'
    exact s.property y z hz ((mem_filter.mp hy).2.trans (mem_filter.mp hz').2.symm)

theorem legal_count144 (i : Fin q) (s : G.State (Fin q)) :
    ((univ.filter (fun v => i ∈ G.legal v s)).card:ℝ) ≤
      ((block144 i s).card:ℝ) + ((extra144 G (block144 i s)).card:ℝ) := by
  rw [←Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro v hv
  by_cases h : v ∈ block144 i s
  · exact mem_union_left _ h
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h,?_⟩)
  exact fun u hu hu' => (G.allowed v s i).mp (mem_filter.mp hv).2 u hu (mem_filter.mp hu').2.symm

theorem state_total144 (hb : 0 ≤ B) (hc : cover144 G d q B) (s : G.State (Fin q)) :
    (∑ v, ((G.legal v s).card:ℝ)) ≤
      (Fintype.card V:ℝ) + q*B + Fintype.card V * ∑ i : Fin q, short144 d i s := by
  have hsum : (∑ i, ((block144 i s).card:ℝ)) = (Fintype.card V:ℝ) := by
    have hm : Set.MapsTo s.val ↑(univ : Finset V) ↑(univ : Finset (Fin q)) :=
      fun _ _ => mem_univ _
    rw [←Nat.cast_sum]
    exact congrArg Nat.cast ((card_eq_sum_card_fiberwise hm).symm.trans card_univ)
  have hl (v : V) : ((G.legal v s).card:ℝ) = ∑ i : Fin q, if i ∈ G.legal v s then (1:ℝ) else 0 := by
    rw [←sum_filter, show univ.filter (fun i => i ∈ G.legal v s) = G.legal v s by ext; simp]
    simp
  simp_rw [hl]
  rw [sum_comm]
  calc
    _ ≤ ∑ i : Fin q, (((block144 i s).card:ℝ) + (B + Fintype.card V * short144 d i s)) := by
      refine sum_le_sum fun i _ => ?_
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact (legal_count144 i s).trans (add_le_add_right (extra_bound144 hb hc i s) _)
    _ = _ := by
      rw [sum_add_distrib,hsum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,←mul_sum,add_assoc]

theorem total144 (he : Nonempty (G.State (Fin q))) (hb : 0 ≤ B) (hc : cover144 G d q B) :
    total143 G q ≤ (Fintype.card V:ℝ) + q*B +
      Fintype.card V * ∑ i : Fin q, tot G.uniform (short144 d i) := by
  rw [total143,sum_comm]
  simp_rw [←mul_sum]
  apply le_trans (sum_le_sum (s:=univ) fun s _ =>
    mul_le_mul_of_nonneg_left (state_total144 hb hc s) (G.uniform_pos s).le)
  simp only [mul_add,sum_add_distrib,←sum_mul,G.uniform_sum,one_mul]
  rw [show (∑ s, G.uniform s * (Fintype.card V * ∑ i : Fin q, short144 d i s)) =
      Fintype.card V * ∑ i : Fin q, tot G.uniform (short144 d i) by
    simp only [mul_left_comm (G.uniform _),←mul_sum,tot]
    simp_rw [mul_sum]
    exact sum_comm]
  
end PaperB.Overlap107
#print axioms PaperB.Overlap107.extra_bound144
#print axioms PaperB.Overlap107.legal_count144
#print axioms PaperB.Overlap107.state_total144
#print axioms PaperB.Overlap107.total144
