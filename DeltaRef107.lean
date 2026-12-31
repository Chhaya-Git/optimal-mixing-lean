module
public import DeltaTilt107

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q : ℕ} {t w v : Cell q → ℝ} {x : Fin q → Fin q → ℝ} {a : Cell q}

def flatLine (i j : Fin q) : ℝ := if j = i then 0 else 1/((q:ℝ)-1)

theorem flat_props (hq : (200:ℝ) ≤ q) (i : Fin q) :
    (∑ j, flatLine i j) = 1 ∧ (q:ℝ)*(∑ j, (flatLine i j)^2) ≤ 2 := by
  have hp : 0 < (q:ℝ)-1 := by linarith
  have hn : 1 ≤ q := by exact_mod_cast (show (1:ℝ) ≤ q by linarith)
  have he : ∑ j, flatLine i j = 1 := by
    rw [←sum_erase_add _ _ (mem_univ i)]
    have h (j) (hj : j ∈ univ.erase i) : flatLine i j = 1/((q:ℝ)-1) :=
      ite_eq_right (mem_erase.mp hj).1
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin,Nat.cast_sub hn,Nat.cast_one,mul_div_cancel₀ _ hp.ne']
    simp [flatLine]
  have hs (j) : (flatLine i j)^2 = flatLine i j * (1/((q:ℝ)-1)) := by
    unfold flatLine;split <;> ring
  refine ⟨he,?_⟩
  simp_rw [hs,←sum_mul,he,one_mul]
  rw [←mul_div_assoc,div_le_iff₀ hp];linarith

theorem ref_distance (H : Balanced x) (hq : (200:ℝ) ≤ q) (a : Cell q) :
    distSq (ref x a) (fun b => flatLine a.1 b.1 * flatLine a.2 b.2) ≤ 4/(q:ℝ)^2*dev x := by
  let p (b : Cell q) := flatLine a.1 b.1 * flatLine a.2 b.2
  let A := avail x a.1 a.2
  let c := (1/((q:ℝ)-1))^2 - (1/q)^2/A
  have hp : 0 < (q:ℝ) := by linarith
  have ha : 1/2 ≤ A := by
    unfold A
    rw [allowed H]
    linarith only [show 2/(q:ℝ) ≤ 1/2 by rw [div_le_iff₀ hp];linarith,H.nn a.1 a.2]
  have ha' : 0 < A := by linarith
  have h (b : Cell q) :
      (ref x a b-p b)^2 + (ref x a b-p b)*(2*c) ≤
      4/(q:ℝ)^2*((q:ℝ)*cell x b-1/q)^2 := by
    by_cases hc : compat a b
    · have he : ref x a b-p b+c = ((q:ℝ)*cell x b-1/q)/(q*A) := by
        rw [ref,ite_eq_left hc]
        simp only [p,flatLine,ite_eq_right hc.1,ite_eq_right hc.2,c]
        change cell x b/A - _ + _ = _
        field_simp;ring
      have hf := sq_nonneg c
      have h₁ : (ref x a b-p b+c)^2 ≤ 4/(q:ℝ)^2*((q:ℝ)*cell x b-1/q)^2 := by
        rw [he,div_pow,mul_pow]
        have h₂ : 1/((q:ℝ)^2*A^2) ≤ 4/(q:ℝ)^2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) ha 2) (sq_nonneg (q:ℝ))]
        rw [div_eq_mul_inv,mul_comm]
        rw [one_div] at h₂
        exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
      linarith only [h₁,hf]
    have he : p b = 0 := by
      unfold compat at hc
      push Not at hc
      by_cases hi : b.1 = a.1
      · simp [p,flatLine,hi]
      simp [p,flatLine,hc hi]
    rw [ref,ite_eq_right hc,he]
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add]
    positivity
  have hsum : ∑ b, p b = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [p,←mul_sum,(flat_props hq _).1,mul_one]
  have he : ∑ b, ((q:ℝ)*cell x b-1/q)^2 = dev x := by rw [Fintype.sum_prod_type];rfl
  have hf := sum_le_sum (s:=univ) fun b _ => h b
  rw [sum_add_distrib,←sum_mul,sum_sub_distrib,(ref_law H a).total,hsum,sub_self,
    zero_mul,add_zero,←mul_sum,he] at hf
  exact hf

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ref_distance
