module
public import Centre56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}

variable {E D : Finset V}
variable {F : Space i t → V → ℝ}

lemma scale (hb : 0 < b) (h : Supported F) (x : V) (D : Finset V) (s : Space i t) :
    slope F b x D s * avg (mass b i t) (ext D) (A x) s =
      avg (mass b i t) (ext D) (fun j => F j x) s := by
  unfold slope
  by_cases v : avg (mass b i t) (ext D) (A x) s = 0
  · rw [v,mul_zero,avg]
    symm
    have z : ∀ j, K (mass b i t) (ext D) s j ≠ 0 → ¬ available i t j.val x := by
      intro j hj e
      have a := single_le_sum (s:=univ)
        (f:=fun r => K (mass b i t) (ext D) s r * A x r)
        (fun r _ => mul_nonneg (nn (pos hb) _ _ r) (by unfold A; split <;> norm_num)) (mem_univ j)
      have k := lt_of_le_of_ne (nn (pos hb) (ext D) s j) (Ne.symm hj)
      simp only [A,e,ite_true,mul_one] at a
      unfold avg mean A at v
      linarith only [a,k,v]
    refine sum_eq_zero fun j _ => ?_
    by_cases u : K (mass b i t) (ext D) s j = 0
    · rw [u,zero_mul]
    simp only [h j x (z j u),mul_zero]
  exact div_mul_cancel₀ _ v

lemma zero (hb : 0 < b) (h : Supported F) (x : V) (D : Finset V) (s : Space i t) :
    avg (mass b i t) (ext D) (err F b x D) s = 0 := by
  unfold err
  rw [avg,Star53.sub]
  change _ - avg _ _ _ _ = _
  rw [pull (measured _ _ _ _),scale hb h]
  exact sub_self _
end Local56
