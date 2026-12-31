module
public import Reference107

@[expose] public section

/-! Row and column sums and the chain rule. The expressions under
a zero source are arbitrary, as the source factor makes them vanish. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

def edgeLaw (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ)
    (e : Cell q × Cell q) := cell x e.1 * freq (P e.1) e.2

variable (D : Profile x P)
include D

theorem Profile.row (a : Cell q) : ∑ b, edgeLaw x P (a,b) = cell x a := by
  simp only [edgeLaw,←mul_sum]
  rcases ((cell_law D.bal).nn a).eq_or_lt with h|h
  · rw [←h,zero_mul]
  rw [(freq_law (D.law a h) D.len).total,mul_one]

theorem Profile.col (b : Cell q) : ∑ a, edgeLaw x P (a,b) = cell x b :=
  (sum_congr rfl fun a _ => D.reversal a b).trans (D.row b)

theorem Profile.edge : Law (edgeLaw x P) := by
  constructor
  · rintro ⟨a,b⟩
    change 0 ≤ cell x a * freq (P a) b
    rcases ((cell_law D.bal).nn a).eq_or_lt with h|h
    · rw [←h,zero_mul]
    exact mul_nonneg h.le ((freq_law (D.law a h) D.len).nn b)
  rw [Fintype.sum_prod_type]
  simp_rw [D.row]
  exact (cell_law D.bal).total

theorem Profile.left_sum (f : Cell q → ℝ) :
    ∑ a, ∑ b, edgeLaw x P (a,b) * f a = ∑ a, cell x a * f a := by
  simp_rw [←sum_mul,D.row]

theorem Profile.right_sum (f : Cell q → ℝ) :
    ∑ a, ∑ b, edgeLaw x P (a,b) * f b = ∑ b, cell x b * f b := by
  rw [sum_comm]
  simp_rw [←sum_mul,D.col]

theorem Profile.chain :
    entropy (edgeLaw x P) =
      entropy (cell x) + ∑ a, cell x a * entropy (freq (P a)) := by
  have he (a b : Cell q) : edgeLaw x P (a,b) * log (edgeLaw x P (a,b)) =
      edgeLaw x P (a,b)*log (cell x a) + cell x a * (freq (P a) b * log (freq (P a) b)) := by
    unfold edgeLaw
    by_cases hx : cell x a = 0
    · simp [hx]
    by_cases hb : freq (P a) b = 0
    · simp [hb]
    rw [log_mul hx hb]
    ring
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  simp only [sum_add_distrib,←mul_sum,mul_neg,sum_neg_distrib]
  rw [D.left_sum (fun a => log (cell x a))]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.edge
#print axioms PaperB.Overlap107.Profile.chain
