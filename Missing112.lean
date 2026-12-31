module
public import Move112
public import Lines111

@[expose] public section

/-! Removing one requirement adds exactly those words missing it and
no other requirement. No positivity or normalization is needed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1400000
variable {q : ℕ}

theorem lack_erase112 {d : ℕ} (I : Finset (Fin q)) (i : Fin q) (w : Fin d → Fin q) :
    lack111 (I.erase i) w = (lack111 I w).erase i := by
  ext j
  simp [lack111,and_assoc]

private theorem word_flag112 {d : ℕ} (E : (Fin d → Cell q) → Prop)
    (t : Cell q → ℝ) (z : Fin d → Cell q) :
    wordWeight E t z = flag111 (E z) * ∏ k, t (z k) := by
  by_cases he : E z <;> simp [he,wordWeight,flag111]

theorem miss_row112 {t : Cell q → ℝ} {I J : Finset (Fin q)} {i : Fin q}
    (d : ℕ) (hi : i ∈ I) :
    covChance111 t d (I.erase i) J - covChance111 t d I J =
      chance (d:=d) (pattern111 I J {i} ∅) t := by
  have _ := hi
  unfold covChance111 chance
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [word_flag112,cover111,pattern111,needs_lack111,lack_erase112,flag_and111]
  rw [←sub_mul,←sub_mul,diff_one111]

theorem miss_col112 {t : Cell q → ℝ} {I J : Finset (Fin q)} {i : Fin q}
    (d : ℕ) (hi : i ∈ J) :
    covChance111 t d I (J.erase i) - covChance111 t d I J =
      chance (d:=d) (pattern111 I J ∅ {i}) t := by
  have _ := hi
  unfold covChance111 chance
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [word_flag112,cover111,pattern111,needs_lack111,lack_erase112,flag_and111]
  rw [←sub_mul,←mul_sub,diff_one111]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.lack_erase112
#print axioms PaperB.Overlap107.miss_row112
#print axioms PaperB.Overlap107.miss_col112
