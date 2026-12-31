module
public import Move112
public import BothStep111

@[expose] public section

/-! Iterate a simultaneous bound on the price of dropping one requirement.
The two sets being removed need not be subsets of the requirements.
Coverage probabilities may vanish. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1400000
variable {q d N : ℕ} {t : Cell q → ℝ} {I J : Finset (Fin q)} {K : ℝ}

private theorem sdiff_insert112 (I A : Finset (Fin q)) (i : Fin q) :
    I \ (insert i A) = (I \ A).erase i := by
  ext j
  simp only [mem_sdiff,mem_insert,mem_erase,not_or]
  tauto

theorem Drop112.drop_rows (H : Drop112 d t I J K) (hk : 0 ≤ K)
    (A : Finset (Fin q)) :
    covChance111 t d (I \ A) J ≤ K^A.card * covChance111 t d I J := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [sdiff_insert112,card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact ((H _ _ sdiff_subset Subset.rfl).1 i).trans (mul_le_mul_of_nonneg_left ih hk)

theorem Drop112.drop_cols (H : Drop112 d t I J K) (hk : 0 ≤ K)
    (B : Finset (Fin q)) :
    covChance111 t d I (J \ B) ≤ K^B.card * covChance111 t d I J := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert j B hj ih =>
    rw [sdiff_insert112,card_insert_of_notMem hj,pow_succ',mul_assoc]
    exact ((H _ _ Subset.rfl sdiff_subset).2 j).trans (mul_le_mul_of_nonneg_left ih hk)

theorem Drop112.drop_many (H : Drop112 d t I J K) (_ht : Law t) (hk : 1 ≤ K)
    (A B : Finset (Fin q)) :
    covChance111 t d (I \ A) (J \ B) ≤
      K^(A.card+B.card) * covChance111 t d I J := by
  have hp := zero_le_one.trans hk
  rw [pow_add,mul_assoc]
  exact ((H.sub Subset.rfl sdiff_subset).drop_rows hp A).trans
    (mul_le_mul_of_nonneg_left (H.drop_cols hp B) (pow_nonneg hp _))

theorem Drop112.more_many (H : Drop112 d t I J K) (ht : Law t) (hk : 1 ≤ K)
    (hbudget : (K^2)^N * K^8 ≤ 1 + tol q/4)
    {A B : Finset (Fin q)} (hcount : A.card+B.card ≤ 8) :
    covChance111 t (d+N) (I \ A) (J \ B) ≤
      (1+tol q/4)*covChance111 t d I J := by
  have hp := zero_le_one.trans hk
  have hx : (K^2)^N * K^(A.card+B.card) ≤ 1+tol q/4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hcount) (by positivity)).trans hbudget
  refine ((H.sub sdiff_subset sdiff_subset).more ht hp N).trans ?_
  refine (mul_le_mul_of_nonneg_left (H.drop_many ht hk A B) (by positivity)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (cov_nn111 ht _ _ _)

/-- The extra-draw estimate in Scale.pattern_sufficient111, in fact
with the stronger coefficient 1 + tol(q)/4 before increasing d to d+1. -/
theorem Drop112.more_erase (H : Drop112 d t I J K) (ht : Law t) (hk : 1 ≤ K)
    (hbudget : (K^2)^N * K^8 ≤ 1 + tol q/4) (b : Cell q) :
    covChance111 t (d+N) (I.erase b.1) (J.erase b.2) ≤
      (1+tol q/3)*covChance111 t (d+1) I J := by
  have h := H.more_many ht hk hbudget (A:={b.1}) (B:={b.2}) (by simp)
  rw [sdiff_singleton_eq_erase,sdiff_singleton_eq_erase] at h
  have hτ : 0 ≤ tol q := by unfold tol; positivity
  exact h.trans (mul_le_mul (by linarith only [hτ]) (cov_steps111 ht I J (Nat.le_succ d))
    (cov_nn111 ht _ _ _) (by positivity))

variable {ℓ r u : ℝ} {b : Cell q}
theorem Drop112.pattern (H : Drop112 d (mix111 t u) I J K)
    (S : Scale (d+1) q ℓ r) (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hk : 1 ≤ K) (hbudget : (K^2)^N*K^8 ≤ 1+tol q/4) (hN : 64*ℓ ≤ N)
    (hb : GoodCell t (tol q) b) (hI : b.1 ∈ I) (hJ : b.2 ∈ J) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) (mix111 t u) ≤
      (1+tol q)*exp (base111 (d+1) t b + u*slope111 (d+1) t b)*
        covChance111 (mix111 t u) (d+1) I J :=
  S.pattern_sufficient111 ht hu hb hI hJ hN
    (H.more_erase (mix_law111 ht hu) hk hbudget b)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Drop112.drop_rows
#print axioms PaperB.Overlap107.Drop112.drop_cols
#print axioms PaperB.Overlap107.Drop112.drop_many
#print axioms PaperB.Overlap107.Drop112.more_many
#print axioms PaperB.Overlap107.Drop112.more_erase
#print axioms PaperB.Overlap107.Drop112.pattern
