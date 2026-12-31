module
public import Squeeze126
public import Point126
public import Series126

@[expose] public section

/-! One-dimensional factorial inversion for finite measures of arbitrary total mass. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {ι : Type} {l : Filter ι} {Ω : ι → Type} [∀ n, Fintype (Ω n)]
  {p : ∀ n, Ω n → ℝ} {Y : ∀ n, Ω n → ℕ} {a C : ℝ}

theorem scalar_limit126
    (hp : ∀ᶠ n in l, ∀ w, 0 ≤ p n w)
    (hm : ∀ m, Tendsto (fun n => ∑ w, p n w * ((Y n w).descFactorial m:ℝ))
      l (nhds (C*a^m))) (x : ℕ) :
    Tendsto (fun n => ∑ w, p n w * (if Y n w = x then (1:ℝ) else 0))
      l (nhds (C*pois125 a x)) := by
  let F (s : ℕ) (n : ι) := ∑ w, p n w * partial126 x (Y n w) s
  apply squeeze126 (F:=F) (series126 x a C)
  · intro s
    have he (n : ι) : F s n =
        ∑ m ∈ range (s+1), ((-1:ℝ)^m / ((x.factorial:ℝ)*m.factorial)) *
        (∑ w, p n w * ((Y n w).descFactorial (x+m):ℝ)) := by
      simp only [F,partial126,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [show F s = _ from funext he]
    unfold limit126
    exact tendsto_finsetSum _ fun m _ => (hm (x+m)).const_mul _
  intro s
  filter_upwards [hp] with n hn
  exact ⟨sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (point126 x (Y n w) s).1 (hn w),
    sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (point126 x (Y n w) s).2 (hn w)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.scalar_limit126
