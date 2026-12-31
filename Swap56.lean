module
public import Pair56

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

lemma match_patch (p : Twin D y s) (g : Safe G E D y) :
    ext E (cross g p).val.1 = ext E p.val.1 := by
  refine out.mpr fun j hj => off_patch (I:=p.val.1.val) (J:=p.val.2.val) hj

lemma swapA (p : Twin D y s) (g : Safe G (ball G x) D y) :
    A x (cross g p).val.2 = A x p.val.1 := by
  have h (v : V) (hv : v ∈ ball G x) :
      v ∈ (cross g p).val.2.val ↔ v ∈ p.val.1.val := in_patch hv
  have e : available i t (cross g p).val.2.val x ↔ available i t p.val.1.val x := by
    unfold available
    rw [h x (mem_insert_self _ _)]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun a => forall_congr' fun ha => ?_
    exact not_congr (h a (mem_insert_of_mem ha))
  simp only [A,e]

lemma weight_joint (b : ℝ) (p : Twin D y s) :
    coeff b D y s p.val.1 * coeff b D y s p.val.2 =
    mass b i t p.val.1 * mass b i t p.val.2 / (denom (mass b i t) (ext D) s)^2 := by
  obtain ⟨h,h',a,a'⟩ := p.property
  simp only [coeff,K,h,h',ite_true,vac,occ,ite_eq_right a,ite_eq_right a',sub_zero,mul_one]
  rw [div_mul_div_comm,sq]

lemma swap_weight (b : ℝ) (p : Twin D y s) (g : Safe G E D y) :
    coeff b D y s (cross g p).val.1 * coeff b D y s (cross g p).val.2 =
    coeff b D y s p.val.1 * coeff b D y s p.val.2 := by
  rw [weight_joint b (cross g p),weight_joint b p]
  exact congrArg (· / _) (weight_patch b t E p.val.1.val p.val.2.val)
end Local56
