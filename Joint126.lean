module
public import Scalar126
public import Pin126

@[expose] public section

/-! Invert one coordinate at a time, absorbing the remaining factors into a nonnegative measure. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {ι : Type} {l : Filter ι} {Ω : ι → Type} [∀ n, Fintype (Ω n)]
  {p : ∀ n, Ω n → ℝ} {I : Type} [Fintype I] [DecidableEq I]
  {Y : ∀ n, Ω n → I → ℕ} {a : I → ℝ}

def joint126 (l : Filter ι) (p : ∀ n, Ω n → ℝ) (Y : ∀ n, Ω n → I → ℕ)
    (a : I → ℝ) :=
  ∀ x : I → ℕ, Tendsto (fun n => ∑ w, p n w *
    ∏ j, ((Y n w j).descFactorial (x j):ℝ)) l (nhds (∏ j, (a j)^(x j)))

theorem pins126 (hp : ∀ᶠ n in l, ∀ w, 0 ≤ p n w)
    (hm : joint126 l p Y a) (S : Finset I) (x : I → ℕ) :
    Tendsto (fun n => ∑ w, p n w * ∏ j, pin126 S x (Y n w) j)
      l (nhds (∏ j, target126 S a x j)) := by
  induction S using Finset.induction_on generalizing x with
  | empty => simpa only [pin126,target126,notMem_empty,ite_false] using hm x
  | @insert i S hi ih =>
    let f (n : ι) (w : Ω n) := p n w * ∏ j ∈ univ.erase i, pin126 S x (Y n w) j
    let C := ∏ j ∈ univ.erase i, target126 S a x j
    have hf : ∀ᶠ n in l, ∀ w, 0 ≤ f n w := by
      filter_upwards [hp] with n h
      exact fun w => mul_nonneg (h w) (prod_nonneg fun _ _ => pin_nn126 _ _ _ _)
    have ht (m : ℕ) : Tendsto (fun n => ∑ w, f n w * ((Y n w i).descFactorial m:ℝ))
        l (nhds (C * (a i)^m)) := by
      simpa only [pin_update126 S hi,target_update126 S hi,←mul_assoc,f,C]
        using ih (Function.update x i m)
    have hz := scalar_limit126 (Y:=fun n w => Y n w i) hf ht (x i)
    simpa only [pin_insert126 S hi,target_insert126 S hi,←mul_assoc,f,C] using hz

theorem joint_atom126 (hp : ∀ᶠ n in l, ∀ w, 0 ≤ p n w)
    (hm : joint126 l p Y a) (x : I → ℕ) :
    Tendsto (fun n => atom125 (p n) (Y n) x) l (nhds (∏ i, pois125 (a i) (x i))) := by
  have hz := pins126 hp hm univ x
  simp only [pin_full126,target126,mem_univ,ite_true,mul_ite,mul_one,mul_zero] at hz
  refine hz.congr fun n => sum_congr rfl fun w _ => ?_
  by_cases h : Y n w = x <;> simp [h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.pins126
#print axioms PaperB.Overlap107.joint_atom126
