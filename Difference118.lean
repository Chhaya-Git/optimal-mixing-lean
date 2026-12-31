module
public import Factor118
public import Experiment118

@[expose] public section

/-! The signed increments count the two orientations of each admissible
pair. Their sum vanishes exactly on reversible decorations. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1600000
variable {V C : Type} [Fintype V] [Fintype C] {d : ℕ} {N : C → Finset C}

def increment118 {C : Type} [Fintype C] {d : ℕ} (N : C → Finset C)
    (p : marked118 C d) (b : reps118 N) : ℤ :=
  ∑ i, ((if (p.1,p.2 i) = b.val then 1 else 0 : ℤ) -
    (if (p.1,p.2 i) = b.val.swap then 1 else 0 : ℤ))

theorem total_incr118 (N : C → Finset C) (f : V → marked118 C d) (b : reps118 N) :
    (∑ v, increment118 N (f v) b) =
      (hist115 (ports115 f) b.val : ℤ) - (hist115 (ports115 f) b.val.swap : ℤ) := by
  unfold increment118 hist115
  rw [←sum_boole,←sum_boole,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [ports115,sum_sub_distrib]
  congr 1
  all_goals
    refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
    split <;> rename_i h <;> simp [h]

theorem rev_iff118 [Nonempty V] (hd : 0 < d)
    (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    (f : V → marked118 C d) (hv : ∀ v i, (f v).2 i ∈ N (f v).1) :
    rev115 f ↔ ∀ b, (∑ v, increment118 N (f v) b) = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have he (b : reps118 N) :
      (∑ v, increment118 N (f v) b) = 0 ↔
      emp115 (ports115 f) b.val = emp115 (ports115 f) b.val.swap := by
    rw [total_incr118,sub_eq_zero,emp115,emp115,
      div_left_inj' (by positivity : (Fintype.card (V × Fin d):ℝ) ≠ 0)]
    exact_mod_cast (Iff.rfl : hist115 (ports115 f) b.val = hist115 (ports115 f) b.val.swap ↔ _)
  constructor
  · exact fun h b => (he b).mpr (h _ _)
  intro h i j
  have hz (k l : C) (hk : l ∉ N k) : emp115 (ports115 f) (k,l) = 0 := by
    have hne (p : V × Fin d) : ports115 f p ≠ (k,l) := by
      intro hp
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      exact hk (hv _ _)
    simp [emp115,hist115,hne]
  by_cases hij : j ∈ N i
  · obtain ⟨⟨b,u⟩,hu⟩ := label_range118 hs hn hij
    change emp115 (ports115 f) (i,j) = emp115 (ports115 f) (i,j).swap
    rw [←hu,label_swap118]
    cases u
    · exact (he b).mp (h b)
    exact ((he b).mp (h b)).symm
  rw [hz i j hij,hz j i (mt (hs i j).mpr hij)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.total_incr118
#print axioms PaperB.Overlap107.rev_iff118
