module
public import EqualWord108
public import Cost107

@[expose] public section

/-! Nonpositivity of the last term after the exact overlap tangent. This
uses the earlier comparison for arbitrary row probabilities and a fixed
number of draws, even when the overlap table has entries of mass zero. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1400000
variable {A : Type*} [Fintype A] {q d : ℕ}
variable {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ}

theorem chance_mono {t : A → ℝ} (ht : Law t) {E F : (Fin d → A) → Prop}
    (h : ∀ z, E z → F z) : chance E t ≤ chance F t := by
  refine sum_le_sum fun z _ => ?_
  unfold wordWeight
  by_cases he : E z
  · rw [ite_eq_left he,ite_eq_left (h z he)]
  rw [ite_eq_right he]
  split
  · exact prod_nonneg fun i _ => ht.nn _
  · exact le_rfl

theorem valid_le_rows (a : Cell q) {t : Cell q → ℝ} (ht : Law t) (d : ℕ) :
    chance (d:=d) (valid a) t ≤ chance (d:=d) (rowEvent (univ.erase a.1) 0) t :=
  chance_mono ht fun _ hz i hi => Or.inr (hz.2.1 i (mem_erase.mp hi).1)

theorem valid_le_p (a : Cell q) {t : Cell q → ℝ} (ht : Law t) (hq : 2 ≤ q)
    (hzero : ∀ j, t (a.1,j) = 0) (d : ℕ) :
    chance (d:=d) (valid a) t ≤ Draw84.p d (q-1) := by
  have hcard : (univ.erase a.1).card = q-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have hn : (univ.erase a.1).Nonempty := card_pos.mp (by rw [hcard]; omega)
  have hsum : ∑ i ∈ univ.erase a.1, lineRow t i = 1 := by
    rw [sum_erase_eq_sub (mem_univ _),(lineRow_law ht).total]
    simp [lineRow,hzero]
  have h := row_coverage_bound ht (univ.erase a.1) hn d
  rw [hcard,hsum] at h
  exact (valid_le_rows a ht d).trans h

variable (D : Profile x P)
include D

theorem Profile.pairHit_le (a : Cell q) (ha : 0 < cell x a) :
    pairHit x P a ≤ Draw84.p d (q-1) := by
  have ht := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  exact valid_le_p a ht (le_trans (by decide : 2 ≤ 3) D.bal.large)
    (fun j => by simp [tilt,ref,compat]) d

theorem Profile.hit_log_point (a : Cell q) (ha : 0 < cell x a) :
    log (pairHit x P a / Draw84.p d (q-1)) ≤ 0 :=
  log_nonpos (div_nonneg (D.hit_pos a ha).le D.p_pos.le)
    ((div_le_one D.p_pos).mpr (D.pairHit_le a ha))

theorem Profile.hit_log_nonpos :
    (∑ a, cell x a * log (pairHit x P a / Draw84.p d (q-1))) ≤ 0 := by
  refine sum_nonpos fun a _ => ?_
  rcases ((cell_law D.bal).nn a).eq_or_lt with ha|ha
  · rw [←ha,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ha.le (D.hit_log_point a ha)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.chance_mono
#print axioms PaperB.Overlap107.valid_le_rows
#print axioms PaperB.Overlap107.valid_le_p
#print axioms PaperB.Overlap107.Profile.pairHit_le
#print axioms PaperB.Overlap107.Profile.hit_log_point
#print axioms PaperB.Overlap107.Profile.hit_log_nonpos
