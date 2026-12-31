module
public import JointBG50

@[expose] public section

/-! The gain in joint acceptance cost is linear in the squared deviation from the uniform table. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50
namespace OverlapBG50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

open DrawO50 MatchBF50 JointBG50 PenaltyBG50 FirstBF50

def both (i j : I × I) := i.1 ≠ j.1 ∧ i.2 ≠ j.2

lemma row {p : I × I → ℝ} (h : Profile p) (i : I × I) :
    ∑ j, (if both i j then p i*p j else 0) =
      p i*(1-1/(Fintype.card I:ℝ)-1/(Fintype.card I:ℝ)+p i) := by
  trans p i*(∑ j, (p j-(if j.1 = i.1 then p j else 0)-
    (if j.2 = i.2 then p j else 0)+(if j = i then p j else 0)))
  · rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases hr : j.1 = i.1 <;> by_cases hc : j.2 = i.2 <;>
      simp [both,Prod.ext_iff,hr,hc,eq_comm (a:=i.1),eq_comm (a:=i.2)]
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,h.law.total,h.row i.1,h.col i.2]
  simp

theorem formula {p : I × I → ℝ} (h : Profile p) (hi : 0 < (Fintype.card I:ℝ)) :
    MatchBF50.total both p = ratio (Fintype.card I)^2 + spread p := by
  rw [MatchBF50.total,Fintype.sum_prod_type,PenaltyBG50.evaluate _ h.law hi]
  simp only [row h,mul_add,← pow_two,sum_add_distrib,← sum_mul,h.law.total]
  unfold ratio
  field_simp
  ring

theorem nonneg {p : I × I → ℝ} (h : Profile p) :
    0 ≤ MatchBF50.total both p :=
  sum_nonneg fun _ _ => by split; exact mul_nonneg (h.law.nonneg _) (h.law.nonneg _); exact le_rfl

end OverlapBG50
#print axioms OverlapBG50.formula
