module
public import RetainStep107
public import TiltCompare107

@[expose] public section

/-! Projection of squared Hellinger distance to either marginal, with the
consequent transfer of the marginal cost from a reference to its tilt. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1300000
variable {q : ℕ} {v w : Cell q → ℝ}

def Mzero (a : Cell q) (t : Cell q → ℝ) :=
  (∑ i ∈ univ.erase a.1, (√(((q:ℝ)-1)*lineRow t i) - 1)^2) +
  ∑ j ∈ univ.erase a.2, (√(((q:ℝ)-1)*lineCol t j) - 1)^2

theorem hell_project {A : Type*} [Fintype A] {f g : A → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (√(∑ i, f i)-√(∑ i, g i))^2 ≤ ∑ i, (√(f i)-√(g i))^2 := by
  have hf' : 0 ≤ ∑ i, f i := sum_nonneg fun i _ => hf i
  have hg' : 0 ≤ ∑ i, g i := sum_nonneg fun i _ => hg i
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => √(f i)) (fun i => √(g i))
  simp only [sq_sqrt (hf _),sq_sqrt (hg _)] at cs
  have hs := Real.sqrt_le_sqrt cs
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul hf'] at hs
  have he (i : A) : (√(f i)-√(g i))^2 = f i + g i - 2*(√(f i)*√(g i)) := by
    rw [sub_sq,sq_sqrt (hf i),sq_sqrt (hg i)]
    ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
  linarith only [(le_abs_self _).trans hs,Real.sq_sqrt hf',Real.sq_sqrt hg']

private theorem line_aggregate {A B : Type*} [Fintype A] [Fintype B]
    (I : Finset A) (f g : A → B → ℝ) (hf : ∀ i j, 0 ≤ f i j) (hg : ∀ i j, 0 ≤ g i j)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    (∑ i ∈ I, (√(Q*(∑ j, f i j))-1)^2) ≤
      2*(∑ i ∈ I, (√(Q*(∑ j, g i j))-1)^2) +
      2*Q*∑ i, ∑ j, (√(f i j)-√(g i j))^2 := by
  have hb (i : A) : (√(Q*(∑ j, f i j))-1)^2 ≤
      2*(√(Q*(∑ j, g i j))-1)^2 + 2*Q*∑ j, (√(f i j)-√(g i j))^2 := by
    have hs := mul_le_mul_of_nonneg_left (hell_project (hf i) (hg i)) hQ
    have he : (√(Q*(∑ j, f i j))-√(Q*(∑ j, g i j)))^2 =
        Q*(√(∑ j, f i j)-√(∑ j, g i j))^2 := by
      rw [Real.sqrt_mul hQ,Real.sqrt_mul hQ,← mul_sub,mul_pow,Real.sq_sqrt hQ]
    rw [← he] at hs
    linarith only [hs,sq_nonneg (√(Q*(∑ j, f i j))-2*√(Q*(∑ j, g i j))+1)]
  have h := sum_le_sum (s:=I) fun i _ => hb i
  rw [sum_add_distrib,←mul_sum,←mul_sum] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ I) fun _ _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _

theorem mzero_compare (a : Cell q) (hv : Law v) (hw : Law w) :
    Mzero a v ≤ 2*Mzero a w + 4*((q:ℝ)-1)*hell v w := by
  have hQ : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr
    (by exact_mod_cast (show 1 ≤ q from lt_of_le_of_lt (Nat.zero_le _) a.1.isLt))
  have hr := line_aggregate (univ.erase a.1) (fun i j => v (i,j)) (fun i j => w (i,j))
    (fun i j => hv.nn _) (fun i j => hw.nn _) hQ
  have hc := line_aggregate (univ.erase a.2) (fun j i => v (i,j)) (fun j i => w (i,j))
    (fun j i => hv.nn _) (fun j i => hw.nn _) hQ
  rw [sum_comm (f:=fun j i => (√(v (i,j))-√(w (i,j)))^2)] at hc
  unfold Mzero lineRow lineCol hell
  rw [Fintype.sum_prod_type]
  linarith only [hr,hc]

theorem mzero_tilt (a : Cell q) (hv : Law v) (hw : Law w)
    (hs : ∀ b, 0 < v b → 0 < w b) :
    Mzero a (tilt v w) ≤ 2*Mzero a w + 6*(q:ℝ)*hell v w := by
  linarith only [mzero_compare a (tilt_law hv hs) hw,hell_nonneg (tilt v w) w,
    mul_le_mul_of_nonneg_left (tilt_hell_sharp hv hw hs) (Nat.cast_nonneg (α:=ℝ) q)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.hell_project
#print axioms PaperB.Overlap107.mzero_compare
#print axioms PaperB.Overlap107.mzero_tilt
