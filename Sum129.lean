module
public import Split129

@[expose] public section

/-! All ordered systems have the same limiting weighted count as the
vertex-disjoint ones when each overlap class has vanishing weight. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Filter
set_option maxHeartbeats 1500000

theorem sum129 {B : Type} [Fintype B] {j : B → ℕ} {d : ℕ}
    {P : ∀ n, space125 d n → ℝ} {a : ℝ}
    (hs : Tendsto (fun n => ∑ σ, P n σ * (systems128 (turn129 j) d n σ : ℝ))
      (evenSizes115 d) (nhds a))
    (hb : ∀ v, Tendsto (fun n => ∑ σ, P n σ * (bad129 j d v n σ : ℝ))
      (evenSizes115 d) (nhds 0)) :
    Tendsto (fun n => ∑ σ, P n σ * (all129 j d n σ : ℝ)) (evenSizes115 d) (nhds a) := by
  let S := range (Fintype.card (pos129 j)+1)
  have he (n : ℕ) : (∑ σ, P n σ * (all129 j d n σ : ℝ)) =
      (∑ σ, P n σ * (systems128 (turn129 j) d n σ : ℝ)) +
      ∑ v ∈ S, ∑ σ, P n σ * (bad129 j d v n σ : ℝ) := by
    simp only [split129,Nat.cast_add,Nat.cast_sum,mul_add,mul_sum,sum_add_distrib]
    exact congrArg (_ + ·) sum_comm
  simp only [he]
  simpa only [sum_const_zero,add_zero] using hs.add (tendsto_finsetSum S fun v _ => hb v)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.sum129
