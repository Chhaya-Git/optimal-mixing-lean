module
public import Tensor125
public import Loss125

@[expose] public section

/-! Two truncations suffice. First choose the number of cycle lengths, then bound the observed count of each length. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {a t : ℕ → ℝ} {b B ε : ℝ}


def full125 (a t : ℕ → ℝ) := exp (∑' i, a i * (t i)^2)
def inverse125 (a t : ℕ → ℝ) := exp (∑' i, invCost125 (a i) (t i))

theorem choose_box125 (a t : ℕ → ℝ) (ht : ∀ i, t i = -1 ∨ 0 < 1+t i)
    (k : ℕ)
    (he : err125 b B 1 (∏ i : Fin k, exp (invCost125 (a i.val) (t i.val)))
      (∏ i : Fin k, exp (a i.val * (t i.val)^2)) < ε) :
    ∃ n : ℕ, err125 b B (∑ x ∈ box125 k n, law125 a x)
      (∑ x ∈ box125 k n, law125 a x / tilt125 a t x)
      (∑ x ∈ box125 k n, law125 a x * (tilt125 a t x)^2) < ε := by
  have h₁ := (tendsto_const_nhds (x:=(1:ℝ))).sub (mass_limit125 a k)
  have h₂ := (inverse_limit125 a t k ht).const_mul (2*b)
  have h₃ := ((tendsto_const_nhds (x:=B)).sub (square_limit125 a t k)).div_const (b^2)
  exact (((h₁.add h₂).add h₃).eventually (gt_mem_nhds he)).exists

theorem choose_lengths125
    (hs : Summable (fun i => a i * (t i)^2))
    (hr : Summable (fun i => invCost125 (a i) (t i)))
    (he : 2*b*inverse125 a t < ε) :
    ∃ k : ℕ, err125 b (full125 a t) 1 (∏ i : Fin k, exp (invCost125 (a i.val) (t i.val)))
      (∏ i : Fin k, exp (a i.val * (t i.val)^2)) < ε := by
  have h₁ := (exp_partial125 hr).const_mul (2*b)
  have h₂ := ((tendsto_const_nhds (x:=full125 a t)).sub (exp_partial125 hs)).div_const (b^2)
  have h₃ := ((tendsto_const_nhds (x:=(1:ℝ)-1)).add h₁).add h₂
  apply (h₃.eventually (gt_mem_nhds ?_)).exists
  simpa only [full125,inverse125,sub_self,zero_add,zero_div,add_zero] using he

end PaperB.Overlap107
#print axioms PaperB.Overlap107.choose_box125
#print axioms PaperB.Overlap107.choose_lengths125
