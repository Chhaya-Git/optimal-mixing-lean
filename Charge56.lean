module
public import Consistent56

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

lemma one (x : V) (s : Space i t) :
    ∑ y ∈ G.nb x, occ y s * A x (toggle y s) ≤ 1 := by
  by_cases k : ∃ y ∈ G.nb x, y ∈ s.val
  · obtain ⟨y,h,e⟩ := k
    rw [sum_eq_single_of_mem y h]
    · simp [occ,e,A]; split <;> norm_num
    intro z _ hz
    by_cases a : z ∈ s.val
    · have v : ¬ available i t (toggle z s).val x := by
        rw [pop a]
        exact fun w => w.2.2 y h (mem_erase.mpr ⟨Ne.symm hz,e⟩)
      simp [A,v]
    simp [occ,a]
  push Not at k
  rw [sum_eq_zero (fun y hy => by simp [occ,k _ hy])]
  norm_num

lemma charge (hb : 0 < b) (h : y ∈ G.nb x) (g : separate G x y) (s : Space i t) :
    let μ := mass b i t
    avg μ (star x) (A x) s * Q b x y s ≤
    avg μ (star x) (fun j => occ y j * A x (toggle y j)) s := by
  intro μ
  have h₀ : y ∈ ball G x := mem_insert_of_mem h
  have v : avg μ (star x) (A y) s ≤ other x y s := by
    rw [← idem (pos hb) (outside g) s]
    refine mono (nn (pos hb) _ _) (fun j => ?_)
    by_cases e : available i t j.val y
    · have k : y ∈ domain t i ∧ ∀ z ∈ G.nb y, z ≠ x → z ∉ j.val :=
        ⟨e.1,fun z a _ => e.2.2 z a⟩
      unfold other A;rw [ite_eq_left k,ite_eq_left e]
    simp only [A,e,ite_false,other]; split <;> norm_num
  have w := insert_avg (fun j => A x (toggle y j)) hb h₀ s
  simp only [twice] at w
  have z : (fun j : Space i t => A y j * A x j) = fun j => other x y j * A x j := by
    funext j; rw [other_both h,mul_comm]
  have g₀ : reads (ext (ball G x)) (other (i:=i) (t:=t) x y) := outside g
  rw [z,pull g₀] at w
  dsimp only [μ,Q] at v ⊢
  unfold star at v ⊢
  rw [w,birth hb h₀,mul_left_comm,mul_comm (avg _ _ _ s)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v (amount hb x _ s).1)
    (rate_pos hb y t).le

end Local56
