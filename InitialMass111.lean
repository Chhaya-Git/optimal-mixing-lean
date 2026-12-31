module
public import Initial111

@[expose] public section

/-! Convert squared relative errors on retained names and the mass
of omitted names to the one-dimensional terms of Mzero. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q : ℕ} {p : Fin q → ℝ} {Q τ : ℝ}

def lineCost111 (Q : ℝ) (a : Fin q) (p : Fin q → ℝ) :=
  ∑ i ∈ univ.erase a, (√(Q*p i)-1)^2

theorem scaled_good111 {x : ℝ} (hx : 0 ≤ x) (h : |x-1| ≤ 1) :
    x*(x-1)^2 ≤ 18*(√x-1)^2 := by
  have hx' : x ≤ 2 := by linarith only [le_abs_self (x-1),h]
  have hs : √x ≤ 2 := (sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hx']⟩)
  have he : x-1 = (√x+1)*(√x-1) := by rw [←sq_sub_sq,sq_sqrt hx,one_pow]
  rw [he,mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have ht : (√x+1)^2 ≤ 3^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hs]) 2
  exact (mul_le_mul hx' ht (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem scaled_bad111 {x : ℝ} (hx : 0 ≤ x) (ht : 0 < τ) (hu : τ ≤ 1)
    (h : τ ≤ |x-1|) :
    x ≤ (36/τ^2)*(√x-1)^2 := by
  have hw : τ*√x ≤ 6*|√x-1| := by
    rcases le_total (√x) 2 with hs|hs
    · have he : x-1 = (√x+1)*(√x-1) := by rw [←sq_sub_sq,sq_sqrt hx,one_pow]
      rw [he,abs_mul,abs_of_nonneg (show 0 ≤ √x+1 by positivity)] at h
      have hb : √x+1 ≤ 3 := by linarith only [hs]
      linarith only [h,mul_le_mul_of_nonneg_right hb (abs_nonneg (√x-1)),
        mul_le_mul_of_nonneg_left hs ht.le]
    linarith only [hs,le_abs_self (√x-1),mul_le_mul_of_nonneg_right hu (sqrt_nonneg x)]
  have hsq := pow_le_pow_left₀ (by positivity) hw 2
  rw [mul_pow,mul_pow,sq_sqrt hx,sq_abs] at hsq
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [hsq]

theorem good_mass111 (hp : Law p) (a : Fin q) (hQ : 0 < Q)
    {I : Finset (Fin q)} (hI : I ⊆ univ.erase a)
    (hg : ∀ i ∈ I, |Q*p i-1| ≤ 1) :
    (∑ i ∈ I, p i * (Q*p i-1)^2) ≤ (18/Q)*lineCost111 Q a p := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hQ,mul_comm _ Q,mul_sum,lineCost111,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hI
    (fun i _ _ => mul_nonneg (by norm_num) (sq_nonneg _)))
  refine sum_le_sum fun i hi => ?_
  rw [←mul_assoc]
  exact scaled_good111 (mul_nonneg hQ.le (hp.nn i)) (hg i hi)

theorem bad_mass111 (hp : Law p) {a : Fin q} (ha : p a = 0) (hQ : 0 < Q)
    (ht : 0 < τ) (hu : τ ≤ 1) {I : Finset (Fin q)}
    (hb : ∀ i ≠ a, i ∉ I → τ ≤ |Q*p i-1|) :
    ∑ i ∈ Iᶜ, p i ≤ (36/τ^2/Q)*lineCost111 Q a p := by
  have he : ∑ i ∈ Iᶜ, p i = ∑ i ∈ Iᶜ.erase a, p i := by
    by_cases h : a ∈ Iᶜ
    · rw [sum_erase_eq_sub h,ha,sub_zero]
    rw [erase_eq_of_notMem h]
  have hsub : Iᶜ.erase a ⊆ univ.erase a := erase_subset_erase _ (subset_univ _)
  rw [he,div_mul_eq_mul_div,le_div_iff₀ hQ,mul_comm _ Q,mul_sum,lineCost111,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => mul_nonneg (by positivity) (sq_nonneg _)))
  refine sum_le_sum fun i hi => ?_
  have h := mem_erase.mp hi
  exact scaled_bad111 (mul_nonneg hQ.le (hp.nn i)) ht hu (hb i h.1 (mem_compl.mp h.2))

theorem singleton_err111 (d : ℕ) (hp : Law p) {a : Fin q} (ha : p a = 0)
    (hQ : 0 < Q) (ht : 0 < τ) (hu : τ ≤ 1) {I : Finset (Fin q)}
    (hI : I ⊆ univ.erase a) (hg : ∀ i ∈ I, |Q*p i-1| ≤ 1)
    (hb : ∀ i ≠ a, i ∉ I → τ ≤ |Q*p i-1|) {v L : ℝ}
    (hf : ∀ i ∈ I, |singletonRatio111 d I p i - v| ≤ L * |Q*p i-1|) :
    err111 p (singletonRatio111 d I p) v ≤
      ((18*L^2 + 36*v^2/τ^2)/Q)*lineCost111 Q a p := by
  have h₀ := good_mass111 hp a hQ hI hg
  have h₁ := bad_mass111 hp ha hQ ht hu hb
  have h₂ := weighted_err111 d I hp (fun i => Q*p i-1) hf h₁
  refine h₂.trans ((add_le_add (mul_le_mul_of_nonneg_left h₀ (sq_nonneg L)) le_rfl).trans_eq ?_)
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.scaled_good111
#print axioms PaperB.Overlap107.scaled_bad111
#print axioms PaperB.Overlap107.good_mass111
#print axioms PaperB.Overlap107.bad_mass111
#print axioms PaperB.Overlap107.singleton_err111
