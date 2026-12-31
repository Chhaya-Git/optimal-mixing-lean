module
public import BothExtra111

@[expose] public section

/-! If each single dropped requirement costs at most K, the recurrence
for an extra draw costs at most K² on every subset of requirements. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {t : Cell q → ℝ} {I J : Finset (Fin q)} {K : ℝ}

def Drop112 (d : ℕ) (t : Cell q → ℝ) (I J : Finset (Fin q)) (K : ℝ) : Prop :=
  ∀ A B : Finset (Fin q), A ⊆ I → B ⊆ J →
    (∀ i, covChance111 t d (A.erase i) B ≤ K * covChance111 t d A B) ∧
    (∀ j, covChance111 t d A (B.erase j) ≤ K * covChance111 t d A B)

theorem Drop112.sub (H : Drop112 d t I J K) {A B : Finset (Fin q)}
    (hA : A ⊆ I) (hB : B ⊆ J) : Drop112 d t A B K :=
  fun U V hu hv => H U V (hu.trans hA) (hv.trans hB)

theorem Drop112.more (H : Drop112 d t I J K) (ht : Law t) (hK : 0 ≤ K) (N : ℕ) :
    covChance111 t (d+N) I J ≤ (K^2)^N * covChance111 t d I J := by
  induction N generalizing I J with
  | zero => simp
  | succ n ih =>
    have h (b : Cell q) :
        covChance111 t (d+n) (I.erase b.1) (J.erase b.2) ≤
          (K^2)^(n+1) * covChance111 t d I J := by
      have hi := erase_subset b.1 I
      have hj := erase_subset b.2 J
      refine (ih (H.sub hi hj)).trans ?_
      rw [pow_succ (K^2) n,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sq,mul_assoc]
      exact ((H _ _ hi Subset.rfl).2 b.2).trans
        (mul_le_mul_of_nonneg_left ((H _ _ Subset.rfl Subset.rfl).1 b.1) hK)
    rw [Nat.add_succ,cov_succ111]
    refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (ht.nn b)).trans_eq ?_
    rw [←sum_mul,ht.total,one_mul]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Drop112.more
