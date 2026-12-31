module
public import Clear58

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Raise58
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

open Rows55
variable {D : Finset V} {U : Finset V}

open Next57
variable {H : ℝ} {w : Space i t → ℝ}

lemma insert_clear (g : regular G N) (hb : 0 < b) (hy : y ∈ N.nb x)
    (hx : x ∈ D) (hv : y ∉ D) (s : Space i t) :
    (1+Star53.act b t y * other x y s) *
      avg (mass b i t) (star x) (clear (insert y D)) s =
      avg (mass b i t) (star x) (clear D) s := by
  have a : y ∈ ball G x := mem_insert_of_mem (g.1 x y hy).1
  have e := insert_avg (clear D) hb a s
  simp_rw [both hx hv] at e
  have f : reads (ext (ball G x)) (other (i:=i) (t:=t) x y) := (outside (g.1 x y hy).2.1)
  rw [pull f] at e
  change (1+_)* avg _ (ext (ball G x)) _ _ = avg _ (ext (ball G x)) _ _
  rw [add_mul,one_mul,mul_assoc,←e,avg,avg,←Star53.add]
  simp_rw [split_clear]
  rfl

lemma tiny {a : ℝ} (h : 0 ≤ a) (u : a ≤ 1) : 1 ≤ (1+a) * damp a := by
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(a/2))) (by linarith : 0 ≤ 1+a)
  unfold damp
  nlinarith only [e,mul_nonneg h (sub_nonneg.mpr u)]

lemma vacancies (g : regular G N) (hb : 0 < b) (hl : ∀ y, Star53.act b t y ≤ 1)
    (h : D ⊆ N.nb x) (s : Space i t) :
    avg (mass b i t) (star x) (clear (insert x D)) s ≤
      damp (∑ y ∈ D, Star53.act b t y * other x y s) := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [sum_empty,damp,zero_div,neg_zero,exp_zero]
    exact (mono (nn (pos hb) _ _) (fun j => (clear_range _ j).2)).trans_eq
      (constant (stoch (pos hb) _ _) _)
  | @insert y D hv ih =>
    obtain ⟨hy,hd⟩ := insert_subset_iff.mp h
    have hyx : y ≠ x := fun e => N.loopless x (e ▸ hy)
    have e := insert_clear g hb hy (mem_insert_self x D)
      (by simp [hyx,hv]) s
    have ha : 0 ≤ Star53.act b t y := (rate_pos hb y t).le
    have hn := mul_nonneg ha (range x y s).1
    have hu := (mul_le_of_le_one_right ha (range x y s).2).trans (hl y)
    rw [insert_comm x y, sum_insert hv]
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1+Star53.act b t y * other x y s)
    rw [e,damp,add_div,neg_add,exp_add,←mul_assoc]
    exact (ih hd).trans (le_mul_of_one_le_left (Real.exp_pos _).le (tiny hn hu))

end Raise58
