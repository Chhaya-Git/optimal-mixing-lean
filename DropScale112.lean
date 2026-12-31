module
public import Extend112
public import Scalar112

@[expose] public section

/-! A multiplicative cost for deleting any good row or column.
Uniform over all subfamilies, for each of the last five word lengths. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {D : ℕ} {ℓ r : ℝ} {t : Cell q → ℝ} {I J : Finset (Fin q)}

theorem Scale.draw_number112 (H : Scale D q ℓ r) :
    ∃ N : ℕ, 128*ℓ ≤ (N:ℝ) ∧ (N:ℝ) ≤ 129*ℓ := by
  refine ⟨⌈128*ℓ⌉₊,Nat.le_ceil _,?_⟩
  have hl : 0 ≤ 128*ℓ := by linarith only [H.lp]
  linarith only [Nat.ceil_lt_add_one hl,H.lp]

theorem Scale.drop112 (H : Scale D q ℓ r) (ht : Law t) (hd : d ≤ D) (hd' : D ≤ d+4)
    (hr : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hc : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q) : Drop112 d t I J (K112 q ℓ) := by
  obtain ⟨N,hn,hn'⟩ := H.draw_number112
  exact drop_induction112 ht H.k_ge112
    (fun i hi => H.can_drop112 hd hd' hn hn' ((lineRow_law ht).nn _) (hr i hi))
    (fun j hj => H.can_drop112 hd hd' hn hn' ((col_law111 ht).nn _) (hc j hj))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.draw_number112
#print axioms PaperB.Overlap107.Scale.drop112
