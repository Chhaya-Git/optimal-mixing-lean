module
public import One68

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}
open Vacant67 Rows55
open Next57 (fill base)
variable {U : Finset V}
open Next57
variable {D : Finset V} {w : V} {F : Space i t → V → ℝ}
    {R δ W : ℝ}

omit [Fintype V] in
lemma rev {z : V} : z ∈ ball G x ↔ x ∈ ball G z := by
  simp only [ball,mem_insert,G.sym x z,eq_comm (a:=z)]

theorem charge (hf : Supported F) (hv : y ∉ ball G w) (b : ℝ) (s : Space i t) :
    cost (fun j => F j w) b y s =
      far G (Flat V) w y * grad F b w y s := by
  have hn : y ∉ G.nb w := fun h => hv (mem_insert_of_mem h)
  simp only [cost,grad,far,hn,ite_false,Flat,one_mul]
  by_cases hy : available i t s.val y
  · by_cases hw : available i t s.val w
    · simp [hy,hw]
    have hu : ¬ available i t (toggle y s).val w := by
      rw [push hy]
      exact fun a => hw ⟨a.1, fun h => a.2.1 (mem_insert_of_mem h),
        fun z hz h => a.2.2 z hz (mem_insert_of_mem h)⟩
    simp [hy,hw,hf s w hw,hf (toggle y s) w hu]
  simp [hy]

lemma count_balls (hr : ∀ y, ((ball G y).card:ℝ) ≤ R) (D : Finset V)
    (p : V → ℝ) (hp : ∀ y, 0 ≤ p y) :
    ∑ v ∈ D, ∑ y ∈ ball G v, p y ≤ R * ∑ y, p y := by
  have e (v : V) : ∑ y ∈ ball G v, p y =
      ∑ y, if v ∈ ball G y then p y else 0 := by
    rw [← sum_filter]
    have k : univ.filter (fun y => v ∈ ball G y) = ball G v := by
      ext z; simp [rev (G:=G) (z:=v) (x:=z)]
    rw [k]
  simp_rw [e]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card (show D.filter (· ∈ ball G y) ⊆ ball G y from
        fun v h => (mem_filter.mp h).2))).trans (hr y)) (hp y)
#print axioms charge

end Smooth68
