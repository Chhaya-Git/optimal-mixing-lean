module
public import Charge56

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

lemma many {α : Type*} (μ : Ω → ℝ) (D : Finset α) (f : α → Ω → ℝ) :
    ∑ x ∈ D, mean μ (f x) = mean μ (fun j => ∑ x ∈ D, f x j) := by
  simp only [mean,mul_sum];rw [sum_comm]

variable {N : Network V}

lemma row (hb : 0 < b) (g : Clean G N) (x : V) (s : Space i t) :
    avg (mass b i t) (star x) (A x) s * ∑ y ∈ N.nb x, Q b x y s ≤ 1 := by
  rw [mul_sum]
  refine (sum_le_sum fun y hy => charge hb (g x y hy).1 (g x y hy).2.1 s).trans ?_
  unfold avg
  rw [many]
  exact (mono (nn (pos hb) _ _) (fun j =>
    (sum_le_sum_of_subset_of_nonneg (show N.nb x ⊆ G.nb x from fun y hy => (g x y hy).1)
      (fun y _ _ => mul_nonneg (by unfold occ;split <;> norm_num) (by unfold A;split <;> norm_num))).trans (one x j))).trans_eq (constant (stoch (pos hb) _ _) _)

lemma chance (hb : 0 < b) (s : Space i t) (x y : V) : 0 ≤ Q b x y s :=
  sum_nonneg fun _ _ => mul_nonneg (nn (pos hb) _ _ _) (by unfold occ;split <;> norm_num)

lemma info (hb : 0 < b) (hs : Supported F) (g : Clean G N) (x : V) (s : Space i t) :
    (data F b).b s x ^ 2 * ∑ y ∈ N.nb x, Q b x y s ≤
    avg (mass b i t) (star x) (fun j => F j x ^ 2) s := by
  let w := ∑ y ∈ N.nb x, Q b x y s
  let a := (data F b).b s x
  have k : 0 ≤ w := sum_nonneg fun _ _ => chance hb _ _ _
  have u := row hb g x s
  have v := mono (nn (pos hb) (star x) s) (fun j => show
      2*(a*w)*F j x - (a*w)^2 * A x j ≤ F j x ^ 2 by
    by_cases e : available i t j.val x
    · rw [A,ite_eq_left e];nlinarith only [sq_nonneg (F j x - a*w)]
    simp [hs j x e,A,e])
  rw [Star53.sub,scalar,scalar] at v
  have d := mul_le_mul_of_nonneg_left u (mul_nonneg (sq_nonneg a) k)
  change 2*(a*w)*a - (a*w)^2*avg (mass b i t) (star x) (A x) s ≤ _ at v
  change a^2*w ≤ _
  change a^2*w*(avg (mass b i t) (star x) (A x) s * w) ≤ _ at d
  unfold avg at *
  nlinarith only [d,v]

end Local56
