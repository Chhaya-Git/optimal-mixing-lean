module
public import Trace116
public import EigenStep116

@[expose] public section

/-! Each column of a transition power is the evolution of a point
indicator. Subtraction of the uniform mass leaves a mean-zero array. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {d q : ℕ} {θ ℓ r : ℝ} {i j k l : Fin q}

def unit116 (q : ℕ) : ℝ := 1/((q:ℝ)*((q:ℝ)-1))

def init116 (b : Cell q) (i j : Fin q) : ℂ :=
  (((if (i,j) = b then (1:ℝ) else 0) - unit116 q : ℝ) : ℂ)

theorem init_total116 (h : k ≠ l) :
    (∑ i, row116 (init116 (k,l)) i) = 0 := by
  have hq : 2 ≤ q := by omega
  have hv : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h₀ : 0 < (q:ℝ) := by linarith
  have h₁ : 0 < (q:ℝ)-1 := by linarith
  have hh : ∑ i, ∑ j ∈ univ.erase i, (if (i,j) = (k,l) then (1:ℝ) else 0) = 1 := by
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · rw [sum_eq_single_of_mem l (mem_erase.mpr ⟨h.symm,mem_univ _⟩),ite_eq_left rfl]
      intro a _ ha
      simp [ha]
    intro a _ ha
    simp [ha]
  unfold row116 init116
  simp only [←Complex.ofReal_sum,sum_sub_distrib,hh,sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_one,unit116]
  rw [←mul_assoc,mul_div_cancel₀ _ (mul_pos h₀ h₁).ne',sub_self,Complex.ofReal_zero]

theorem init_iter116 (θ : ℝ) (b : Cell q) (n : ℕ) (h : i ≠ j) :
    (step116 θ)^[n] (init116 b) i j =
      (((trans116 q θ ^ n) (i,j) b - unit116 q : ℝ) : ℂ) := by
  induction n generalizing i j with
  | zero => simp only [Function.iterate_zero_apply,pow_zero,Matrix.one_apply,init116]
  | succ n ih =>
    let g := fun c : Cell q => (trans116 q θ ^ n) c b - unit116 q
    have hg : (trans116 q θ ^ (n+1)) (i,j) b - unit116 q =
        base116 q θ * ∑ k ∈ univ.erase j, g (j,k) + θ * g (j,i) := by
      rw [←left116 θ h g,pow_succ',Matrix.mul_apply]
      simp only [g,mul_sub,sum_sub_distrib,←sum_mul,row_sum116 θ h,one_mul]
    have hs : (∑ k ∈ univ.erase j, (step116 θ)^[n] (init116 b) j k) =
        ((∑ k ∈ univ.erase j, g (j,k) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun k hk => ih (Ne.symm (mem_erase.mp hk).1)
    rw [hg,Function.iterate_succ_apply',step116,ite_eq_right h,hs,ih h.symm,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
    rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.init_total116
#print axioms PaperB.Overlap107.init_iter116
