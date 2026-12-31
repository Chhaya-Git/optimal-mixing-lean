module
public import ColumnPower116

@[expose] public section

/-! A bound for the initial arrays and for the trace by summing
off-diagonal indicator estimates. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {d q : ℕ} {θ ℓ r : ℝ} {i j k l : Fin q}

def columnSize116 (q : ℕ) := (q:ℝ)*(1+|unit116 q|)

theorem init_le116 (a : Cell q) (i j : Fin q) : ‖init116 a i j‖ ≤ 1+|unit116 q| := by
  rw [init116,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add_left ?_ _)
  split <;> norm_num

theorem init_size116 (hq : 2 ≤ q) {b : ℝ} (hb : b ≤ 1) (a : Cell q) :
    (∀ i j, i ≠ j → ‖init116 a i j‖ ≤ columnSize116 q) ∧
    (∀ i, ‖row116 (init116 a) i‖ ≤ columnSize116 q) ∧
    (∀ i, b*‖col116 (init116 a) i‖ ≤ columnSize116 q) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hn (i : Fin q) (g : Fin q → ℂ) (h : ∀ j, ‖g j‖ ≤ 1+|unit116 q|) :
      ‖∑ j ∈ univ.erase i, g j‖ ≤ columnSize116 q := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => h j)).trans ?_)
    rw [sum_const,nsmul_eq_mul,columnSize116]
    have hh := (card_le_univ (univ.erase i)).trans_eq (Fintype.card_fin q)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)
  refine ⟨fun i j _ => (init_le116 a i j).trans (le_mul_of_one_le_left (by positivity) hq'),
    fun i => hn i _ (init_le116 a i),fun j => ?_⟩
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hn j _ fun i => init_le116 a i j)

theorem delta_sum116 (hq : 2 ≤ q) (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    delta116 q θ n = ∑ i, ∑ j ∈ univ.erase i,
      ((trans116 q θ ^ n) (i,j) (i,j) - unit116 q) := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h₀ : 0 < (q:ℝ) := by linarith
  have h₁ : 0 < (q:ℝ)-1 := by linarith
  change (∑ p : Cell q, (trans116 q θ ^ n) p p) - 1 = _
  rw [Fintype.sum_prod_type]
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ q),
    Nat.cast_one,unit116]
  rw [←mul_assoc,mul_div_cancel₀ _ (mul_pos h₀ h₁).ne']
  refine congrArg (fun a : ℝ => a-1) (sum_congr rfl fun i _ => ?_)
  rw [←add_sum_erase _ _ (mem_univ i),diag_pow116 θ hn,zero_add]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.init_size116
#print axioms PaperB.Overlap107.delta_sum116
