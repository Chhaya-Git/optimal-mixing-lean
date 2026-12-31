module
public import Spectral45

@[expose] public section

/-! Under the expansion estimate, every level `T_i` of the sweep has at most `|T_0|` sites,
so `T = ⋃_{i=1}^{5} T_i` has at most `5 |T_0|` sites. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Marked44 Root44 Clipped44 Boundary44 Spectral45
open Rare44 (ind)

namespace Shrink45
variable {V : Type*} [Fintype V]

/-- One sweep step: sites with more than `2D` neighbours in `S` are at most `|S|`. -/
lemma step (G : Network V) (S : V → Prop) (d : ℝ) (D : ℕ) (hd : 2 ≤ d) (hD : 0 < (D : ℝ))
    (hbig : 10^6 * d ≤ (D:ℝ)^2)
    (hs : d^2 * ((univ.filter S).card : ℝ) ≤ (D:ℝ)^2 * Fintype.card V)
    (he : expansion G d) :
    ((univ.filter (fun v => 2 * D < ((G.nb v).filter S).card)).card : ℝ) ≤
      ((univ.filter S).card : ℝ) := by
  set f : V → ℝ := fun v => if S v then 1 else 0 with hf
  have h := he f (fun v => by simp only [hf]; split_ifs <;> norm_num)
  have hrow : ∀ x, (∑ y ∈ G.nb x, f y) = (((G.nb x).filter S).card : ℝ) := by
    intro x; simp [hf, sum_boole]
  have hsq : (∑ x, (f x)^2) = ((univ.filter S).card : ℝ) := by
    rw [← sum_boole]; refine sum_congr rfl fun x _ => ?_
    simp only [hf]; split_ifs <;> norm_num
  have hsum : (∑ y, f y) = ((univ.filter S).card : ℝ) := by simp [hf, sum_boole]
  simp only [hrow, hsq, hsum] at h
  set s : ℝ := ((univ.filter S).card : ℝ)
  set S' := univ.filter (fun v => 2 * D < ((G.nb v).filter S).card)
  have hlow : (S'.card : ℝ) * (4 * (D:ℝ)^2) ≤
      ∑ x, ((((G.nb x).filter S).card : ℝ))^2 := by
    calc (S'.card : ℝ) * (4 * (D:ℝ)^2) = ∑ x ∈ S', 4 * (D:ℝ)^2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S', ((((G.nb x).filter S).card : ℝ))^2 := by
          refine sum_le_sum fun x hx => ?_
          have hx' : (2 * D + 1 : ℝ) ≤ (((G.nb x).filter S).card : ℝ) := by
            have := (mem_filter.1 hx).2
            exact_mod_cast this
          nlinarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have hs0 : 0 ≤ s := by positivity
  have hrank : d^2 / (Fintype.card V : ℝ) * s^2 ≤ (D:ℝ)^2 * s := by
    by_cases hn : (Fintype.card V : ℝ) = 0
    · rw [hn, div_zero, zero_mul]; positivity
    have hn' : 0 < (Fintype.card V : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hn)
    rw [div_mul_eq_mul_div, div_le_iff₀ hn']
    nlinarith [mul_le_mul_of_nonneg_right hs hs0]
  have hD2 : 0 < (D:ℝ)^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hbig hs0]

theorem shrink (G : Network V) (T : V → Prop) (d : ℝ) (D : ℕ) (hd : 2 ≤ d) (hD : 0 < (D : ℝ))
    (hbig : 10^6 * d ≤ (D:ℝ)^2)
    (hs : d^2 * ((univ.filter T).card : ℝ) ≤ (D:ℝ)^2 * Fintype.card V)
    (he : Spectral45.expansion G d) :
    ((univ.filter (Boundary44.inT G.nb T D 4)).card : ℝ) ≤
      5 * ((univ.filter T).card : ℝ) := by
  have hlev : ∀ i, ((univ.filter (lev G.nb T (2 * D) i)).card : ℝ) ≤
      ((univ.filter T).card : ℝ) := by
    intro i
    induction i with
    | zero => rw [lev_zero]
    | succ i ih =>
      have hsi : d^2 * ((univ.filter (lev G.nb T (2 * D) i)).card : ℝ) ≤
          (D:ℝ)^2 * Fintype.card V :=
        le_trans (mul_le_mul_of_nonneg_left ih (sq_nonneg d)) hs
      refine le_trans ?_ ih
      have := step G (lev G.nb T (2 * D) i) d D hd hD hbig hsi he
      simpa only [lev_succ] using this
  have hsub : univ.filter (inT G.nb T D 4) ⊆
      (range 5).biUnion (fun i => univ.filter (lev G.nb T (2 * D) (i + 1))) := by
    intro v hv
    obtain ⟨i, hi1, hi2, hi⟩ := (mem_filter.1 hv).2
    refine mem_biUnion.2 ⟨i - 1, mem_range.2 (by omega), mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rwa [Nat.sub_add_cancel hi1]
  calc ((univ.filter (inT G.nb T D 4)).card : ℝ)
      ≤ (((range 5).biUnion (fun i => univ.filter (lev G.nb T (2 * D) (i + 1)))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ i ∈ range 5, ((univ.filter (lev G.nb T (2 * D) (i + 1))).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ range 5, ((univ.filter T).card : ℝ) := sum_le_sum fun i _ => hlev (i + 1)
    _ = 5 * ((univ.filter T).card : ℝ) := by simp

end Shrink45

#print axioms Shrink45.step
#print axioms Shrink45.shrink
