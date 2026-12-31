module
public import InitialMass111

@[expose] public section

/-! A pairwise Lipschitz estimate on the required names is sufficient.
Centre at a required name whose scaled probability is nearest to one.
No assumption about the number of omitted names is used. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {q d : ℕ} {p : Fin q → ℝ} {Q τ L B : ℝ}

/-- These are just the two one-dimensional bounds needed on the
required names, together with their defining marginal cutoffs. -/
structure RatioControl111 (d : ℕ) (p : Fin q → ℝ) (a : Fin q)
    (I : Finset (Fin q)) (Q τ L B : ℝ) : Prop where
  sub : I ⊆ univ.erase a
  good : ∀ i ∈ I, |Q*p i-1| ≤ 1
  bad : ∀ i ≠ a, i ∉ I → τ ≤ |Q*p i-1|
  small : ∀ i ∈ I, |singletonRatio111 d I p i| ≤ B
  diff : ∀ i ∈ I, ∀ j ∈ I,
    |singletonRatio111 d I p i - singletonRatio111 d I p j| ≤ L * |Q*p i-Q*p j|

variable {I J : Finset (Fin q)} {a : Fin q}

theorem RatioControl111.centre (C : RatioControl111 d p a I Q τ L B)
    (hL : 0 ≤ L) (hB : 0 ≤ B) :
    ∃ v : ℝ, |v| ≤ B ∧
      ∀ i ∈ I, |singletonRatio111 d I p i - v| ≤ 2*L * |Q*p i-1| := by
  rcases I.eq_empty_or_nonempty with hI|hI
  · exact ⟨0,by simpa using hB,by simp [hI]⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image I (fun j => |Q*p j-1|) hI
  refine ⟨_,C.small j hj,fun i hi => (C.diff i hi j hj).trans ?_⟩
  have ht : |Q*p i-Q*p j| ≤ 2*|Q*p i-1| := by
    linarith only [abs_sub_le (Q*p i) 1 (Q*p j),hmin i hi,abs_sub_comm (Q*p j) 1]
  linarith only [mul_le_mul_of_nonneg_left ht hL]

theorem RatioControl111.variance (C : RatioControl111 d p a I Q τ L B)
    (hp : Law p) (ha : p a = 0) (hQ : 0 < Q)
    (ht : 0 < τ) (hu : τ ≤ 1) (hL : 0 ≤ L) (hB : 0 ≤ B) :
    err111 p (singletonRatio111 d I p) (avg111 p (singletonRatio111 d I p)) ≤
      ((72*L^2 + 36*B^2/τ^2)/Q)*lineCost111 Q a p := by
  obtain ⟨v,hv,hf⟩ := C.centre hL hB
  have hv' := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at hv'
  refine (err_min111 hp _ v).trans ((singleton_err111 d hp ha hQ ht hu C.sub C.good
    C.bad hf).trans ?_)
  rw [show 18*(2*L)^2 = 72*L^2 by ring]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (add_le_add le_rfl
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv' (by norm_num)) (sq_nonneg _))) hQ.le)
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem initial_mzero111 {t : Cell q → ℝ} {s : Cell q}
    (ht : Law t) (hs : ∀ b, 0 < t b → compat s b)
    (hq : 1 < (q:ℝ)) (hτ : 0 < τ) (hu : τ ≤ 1) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hI : RatioControl111 d (lineRow t) s.1 I ((q:ℝ)-1) τ L B)
    (hJ : RatioControl111 d (lineCol t) s.2 J ((q:ℝ)-1) τ L B) :
    |subsetSlope111 (d+1) I J t 0| ≤
      ((d:ℝ)+1)/2 * ((72*L^2 + 36*B^2/τ^2)/((q:ℝ)-1)) * Mzero s t := by
  have hr : lineRow t s.1 = 0 :=
    sum_eq_zero fun j _ => (ht.nn (s.1,j)).eq_or_lt.elim Eq.symm fun h =>
      ((hs _ h).1 rfl).elim
  have hc : lineCol t s.2 = 0 :=
    sum_eq_zero fun i _ => (ht.nn (i,s.2)).eq_or_lt.elim Eq.symm fun h =>
      ((hs _ h).2 rfl).elim
  have h₁ := hI.variance (lineRow_law ht) hr (sub_pos.mpr hq) hτ hu hL hB
  have h₂ := hJ.variance (col_law111 ht) hc (sub_pos.mpr hq) hτ hu hL hB
  have h := add_le_add h₁ h₂
  rw [←mul_add] at h
  rw [mul_assoc]
  exact (abs_initial_subset111 d I J ht _ _).trans
    (mul_le_mul_of_nonneg_left h (by positivity))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.RatioControl111.centre
#print axioms PaperB.Overlap107.RatioControl111.variance
#print axioms PaperB.Overlap107.initial_mzero111
