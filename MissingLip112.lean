module
public import MissingBlank112

@[expose] public section

/-! Replacing one blank mass by a larger one changes an avoidance
probability by at most twice the number of draws times the mass change,
relative to the larger probability. The avoided label has mass at most
one half, so restoring one draw costs at most a factor of two. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 2200000
variable {q d : ℕ} {I A : Finset (Fin q)} {p : Fin q → ℝ} {i j : Fin q}

theorem avoid_lip112 (hp : Law p) (hi : i ∉ A) (hj : j ∉ A) (hle : p i ≤ p j)
    (hb : p i ≤ 1/2) (d : ℕ) :
    avoid112 p d A j ≤ avoid112 p d A i ∧
    avoid112 p d A i - avoid112 p d A j ≤ 2*d*(p j-p i)*avoid112 p d A i := by
  by_cases he : i = j
  · subst j
    simp
  induction d generalizing A with
  | zero =>
    have h : avoid112 p 0 A i = avoid112 p 0 A j := by
      simp [avoid112,chance,wordWeight]
    simp [h]
  | succ d ih =>
    let U := (univ.erase i).erase j
    let X := fun l => ∑ k ∈ U, p k * avoid112 p d (A.erase k) l
    let c : ℝ := 2*d*(p j-p i)
    have hc : 0 ≤ c := mul_nonneg (by positivity) (sub_nonneg.mpr hle)
    have h₁ : avoid112 p (d+1) A i = X i + p j * avoid112 p d A i :=
      avoid_blank112 p d A hj (Ne.symm he)
    have h₂ : avoid112 p (d+1) A j = X j + p i * avoid112 p d A j := by
      rw [avoid_blank112 p d A hi he,erase_right_comm]
    have h₃ (k) := ih (A:=A.erase k) (fun h => hi (mem_erase.mp h).2)
      (fun h => hj (mem_erase.mp h).2)
    have h₄ : X j ≤ X i := sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (h₃ k).1 (hp.nn _)
    have h₅ : X i-X j ≤ c*X i := by
      unfold X
      rw [←sum_sub_distrib,mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [←mul_sub,mul_left_comm c]
      exact mul_le_mul_of_nonneg_left (h₃ k).2 (hp.nn _)
    have h₆ := ih hi hj
    have h₇ := mul_le_mul hle h₆.1 (avoid_nonneg112 hp d A j) (hp.nn _)
    refine ⟨by linarith only [h₁,h₂,h₄,h₇],?_⟩
    have h₈ : p i * (avoid112 p d A i - avoid112 p d A j) ≤ c*(p j*avoid112 p d A i) := by
      refine (mul_le_mul_of_nonneg_left h₆.2 (hp.nn i)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (avoid_nonneg112 hp _ _ _)) hc
    have h₉ : avoid112 p d A i ≤ 2 * avoid112 p (d+1) A i := by
      linarith only [avoid_grow112 hp d A i,mul_le_mul_of_nonneg_right hb (avoid_nonneg112 hp d A i)]
    rw [Nat.cast_succ]
    have h₁₀ := congrArg (fun v => c*v) h₁
    change c*avoid112 p (d+1) A i = _ at h₁₀
    rw [show 2*((d:ℝ)+1)*(p j-p i) = c+2*(p j-p i) by unfold c;ring]
    linarith only [h₁,h₂,h₅,h₈,h₁₀,mul_le_mul_of_nonneg_left h₉ (sub_nonneg.mpr hle)]

theorem singleton_diff112 (p : Fin q → ℝ) (d : ℕ) (hi : i ∈ I) (hj : j ∈ I)
    (he : i ≠ j) :
    singletonLine111 d I p i - singletonLine111 d I p j =
      avoid112 p d ((I.erase i).erase j) i - avoid112 p d ((I.erase i).erase j) j := by
  have hu : insert i ((I.erase i).erase j) = I.erase j := by
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨he,hi⟩)]
  have hv : insert j ((I.erase i).erase j) = I.erase i :=
    insert_erase (mem_erase.mpr ⟨he.symm,hj⟩)
  rw [singleton_eq112 p d hi,singleton_eq112 p d hj]
  simp only [avoid_eq112,insert_erase hi,insert_erase hj,hu,hv]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.avoid_lip112
#print axioms PaperB.Overlap107.singleton_diff112
