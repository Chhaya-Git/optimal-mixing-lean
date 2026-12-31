module
public import Single87
public import Weight87

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Finset Real

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem mean_nonneg (p : α → ℝ) (hp : ∀ i, 0 ≤ p i)
    (F : (α → ℕ) → ℝ) (hF : ∀ N, 0 ≤ F N) (d : ℕ) (N : α → ℕ) :
    0 ≤ expect p d F N := by
  induction d generalizing N with
  | zero => exact hF N
  | succ d ih =>
    exact sum_nonneg fun a _ => mul_nonneg (hp a) (ih (addLetter N a))

private theorem mean_sub_mul (p : α → ℝ) (d : ℕ) (F G : (α → ℕ) → ℝ)
    (t : ℝ) (N : α → ℕ) :
    expect p d (fun c => F c - t * G c) N =
      expect p d F N - t * expect p d G N := by
  induction d generalizing N with
  | zero => rfl
  | succ d ih =>
    simp only [expect, ih, mul_sub, sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

/-- Integrated singleton penalties. The draws have letter probabilities p.
Conditional on seeing i once, its expected penalty is the loss for flexible
mass u i. Letters outside R can take any part of the total mass. -/
theorem collapsed_bound (p u : α → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ p i)
    (hs : ∑ i, p i = 1) (R : Finset α) (d : ℕ) :
    expect p d (otherWeight (fun i => loss (u i) (p i)) R) 0 ≤
      expect p d (otherWeight (fun _ => 0) R) 0 *
        exp (-(1-exp (-1)) * ∑ i ∈ R, (d:ℝ)*u i*(1-p i)^(d-1)) := by
  have hp (i : α) := (hu i).trans (hv i)
  -- Mask the parameters, not the draw law, outside R. This makes the
  -- auxiliary comparisons in insert_penalties trivial at those letters.
  let U (i : α) := if i ∈ R then u i else 0
  let V (i : α) := if i ∈ R then p i else 0
  have hU (i : α) : 0 ≤ U i := by unfold U; split <;> simp [hu]
  have hV (i : α) : U i ≤ V i := by unfold U V; split <;> simp [hv]
  let a (S : Finset α) (i : α) := if i ∈ S then loss (U i) (V i) else 0
  have ha (S : Finset α) (i : α) : a S i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold a
    split
    · exact ⟨loss_nonneg (hU i) ((hU i).trans (hV i)), loss_le_one (hU i) (hV i)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let F (S : Finset α) (i : α) := otherWeight (a S) (R.erase i)
  let W (S : Finset α) := expect p d (otherWeight (a S) R) 0
  let J (S : Finset α) (i : α) := expect p d (indEq i 1 (F S i)) 0
  have hF (S : Finset α) (i : α) : ∀ N, 0 ≤ F S i N :=
    other_nonneg (fun j => (ha S j).2) _
  have hw (S : Finset α) : 0 ≤ W S :=
    mean_nonneg p hp _ (other_nonneg (fun j => (ha S j).2) R) d 0
  have hit (S : Finset α) (i : α) (hi : i ∉ S) (hiR : i ∈ R) :
      otherWeight (a S) R = indGe i 1 (F S i) := by
    funext N
    rw [factor_insertion _ R i hiR]
    simp only [indGe, F, show a S i = 0 by simp [a, hi], zero_mul, sub_zero]
    split_ifs <;> first | rfl | omega
  have step (S : Finset α) (i : α) (hi : i ∉ S) :
      W (insert i S) = W S - loss (U i) (V i) * J S i := by
    have same (T : Finset α) (ht : i ∉ T) (N : α → ℕ) :
        otherWeight (a (insert i S)) T N = otherWeight (a S) T N := by
      apply prod_congr rfl
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact ht hj
      simp [a, hji]
    by_cases hiR : i ∈ R
    · have h : otherWeight (a (insert i S)) R = fun N =>
          otherWeight (a S) R N - loss (U i) (V i) * indEq i 1 (F S i) N := by
        funext N
        rw [factor_insertion _ R i hiR, same _ (notMem_erase _ _),
            factor_insertion (a S) R i hiR]
        simp [a, hi, indEq, F]
      unfold W J
      rw [h, mean_sub_mul]
    · have h := funext (same R hiR)
      simp [W, h, U, V, hiR, loss]
  have lower (S : Finset α) (i : α) (hi : i ∉ S) :
      (d : ℝ) * V i * (1 - V i)^(d-1) * W S ≤ J S i := by
    by_cases hiR : i ∈ R
    · have hm : AddMonotone (F S i) :=
        fun N j => other_mono (ha S) (R.erase i) (le_addLetter N j)
      have hinv : AddInvariant i (F S i) :=
        fun N => other_ignore (a S) R i _ _ (fun _ hj => addLetter_ne N hj.symm)
      unfold W
      rw [hit S i hi hiR, show V i = p i by simp [V, hiR]]
      exact single_coord_comparison_zero p i hp hs (F S i) (hF S i) hm hinv d
    · simp only [V, ite_eq_right hiR, mul_zero, zero_mul]
      exact mean_nonneg p hp _ (fun N => by unfold indEq; split; exact hF S i N; exact le_rfl) d 0
  have h := insert_penalties R d U V W J hU hV hw step lower
  have hR : otherWeight (a R) R = otherWeight (fun i => loss (u i) (p i)) R := by
    funext N
    apply prod_congr rfl
    intro i hi
    simp [a, U, V, hi]
  have hsum : (∑ i ∈ R, (d : ℝ)*U i*(1-V i)^(d-1)) =
      ∑ i ∈ R, (d : ℝ)*u i*(1-p i)^(d-1) := by
    apply sum_congr rfl
    intro i hi
    simp [U, V, hi]
  unfold W at h
  rw [hR, hsum, show a ∅ = fun _ => 0 by funext i; simp [a]] at h
  exact h

end PaperB.Penalty87

#print axioms PaperB.Penalty87.collapsed_bound
