module
public import Rows129

@[expose] public section

/-! Split the ordered tour count into systems on distinct vertices and
the remaining systems, classified by the number of vertices used. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

variable {B : Type} [Fintype B]

def all129 (j : B → ℕ) (d n : ℕ) (σ : space125 d n) : ℕ :=
  if h : Even (n*d) then (univ.filter (fit129 j (mate115 (deal125 h) σ))).card else 0

def bad129 (j : B → ℕ) (d v n : ℕ) (σ : space125 d n) : ℕ :=
  if h : Even (n*d) then (univ.filter (fun x : system128 (pos129 j) (Fin n) d =>
    fit129 j (mate115 (deal125 h) σ) x ∧ ¬ distinct129 x ∧ (sites128 x).card = v)).card else 0

theorem split129 (j : B → ℕ) (d n : ℕ) (σ : space125 d n) :
    all129 j d n σ = systems128 (turn129 j) d n σ +
      ∑ v ∈ range (Fintype.card (pos129 j)+1), bad129 j d v n σ := by
  by_cases h : Even (n*d)
  · simp only [all129,systems128,bad129,h,↓reduceDIte]
    let p := mate115 (deal125 h) σ
    let T := univ.filter (fit129 j p)
    have he : Set.MapsTo (fun x : system128 (pos129 j) (Fin n) d => (sites128 x).card)
        ↑(T.filter fun x => ¬distinct129 x) ↑(range (Fintype.card (pos129 j)+1)) := by
      intro x _
      exact mem_range.mpr (Nat.lt_succ_of_le (card_image_le.trans_eq card_univ))
    refine (card_filter_add_card_filter_not (s:=T) distinct129).symm.trans ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · congr 1
      ext x
      simp only [T,p,mem_filter,mem_univ,true_and,realizes_iff129]
    rw [card_eq_sum_card_fiberwise he]
    refine sum_congr rfl fun v _ => ?_
    congr 1
    ext x
    simp only [T,p,mem_filter,and_assoc]
  simp [all129,systems128,bad129,h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.split129
