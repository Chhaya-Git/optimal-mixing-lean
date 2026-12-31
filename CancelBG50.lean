module
public import OverlapBG50

@[expose] public section

/-! The entropy loss absorbs the gain in matching probability at every overlap. -/
noncomputable section
open scoped Classical
open Finset Real HistBE50 ProjectBE50 ModeBE50
namespace CancelBG50
set_option maxHeartbeats 1900000
variable {V X Y I J : Type*} [Fintype V] [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : V → I} {f : I → ℕ} {n d m s t k : ℕ} {ℓ z a b c : ℝ}

open JointBG50 PenaltyBG50 FirstBF50 OverlapBG50

structure Admissible (k d : ℕ) (ℓ : ℝ) : Prop where
  min : 2 ≤ k
  scale : ScalarBG50.Scale k ℓ
  fit : (d:ℝ) ≤ 2*charge k ℓ*ratio k^2

def scale (n k m : ℕ) := (k:ℝ)^n * ratio k^m

lemma share (H : Admissible k d ℓ) (h : n*d = 2*m) (ha : 0 ≤ a) :
    (m:ℝ)*(a/ratio k^2) ≤ n*(charge k ℓ*a) := by
  have he : (n:ℝ)*d = 2*m := by exact_mod_cast h
  have hp := FirstBF50.pos H.min
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left H.fit (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ha),
    congrArg (fun x => x*a) he]

lemma bound {p : I × I → ℝ} (hp : Profile p)
    (H : Admissible (Fintype.card I) d ℓ) (h : n*d = 2*m) :
    exp (n*entropy p) * MatchBF50.total both p ^ m ≤ scale n (Fintype.card I) m ^ 2 := by
  let k := Fintype.card I
  have hr : 0 < ratio k := FirstBF50.pos H.min
  have hk : 0 < (k:ℝ) := radius H.scale
  have hu : MatchBF50.total both p ≤ exp (spread p/ratio k^2)*ratio k^2 := by
    rw [formula hp hk]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
      (by positivity : 0 ≤ ratio k^2))
    exact le_of_eq (by rw [add_mul,div_mul_cancel₀ _ (by positivity),one_mul,add_comm])
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (OverlapBG50.nonneg hp) hu m) (exp_pos _).le).trans ?_
  rw [mul_pow,← exp_nat_mul,← mul_assoc,← exp_add]
  have he : (n:ℝ)*entropy p+m*(spread p/ratio k^2) ≤ n*log ((k:ℝ)^2) := by
    linarith only [share H h (PenaltyBG50.nonneg p),
      mul_le_mul_of_nonneg_left (PenaltyBG50.bound p hp.law H.scale hp.small)
        (Nat.cast_nonneg (α:=ℝ) n)]
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (by positivity :
    0 ≤ (ratio k ^ 2)^m)).trans_eq ?_
  rw [exp_nat_mul,exp_log (by positivity),scale,mul_pow,pow_right_comm (k:ℝ),
    pow_right_comm (ratio k)]

end CancelBG50
#print axioms CancelBG50.bound
