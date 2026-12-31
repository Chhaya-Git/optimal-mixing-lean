module
public import BothLine111
public import Support111

@[expose] public section

/-! Exact relation between the surviving mass and the exponential along
the interpolation. We make explicit the change from d draws to d−1. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q d : ℕ} {a b : Cell q} {t : Cell q → ℝ} {u ε : ℝ}

theorem both_exp111 (ht : Law t) (b : Cell q) (u : ℝ) (n : ℕ) :
    exp (base111 n t b + u*slope111 n t b) =
      exp ((n:ℝ)*(bothMass111 (mix111 t u) b - 1)) := by
  rw [bothMass111,row_mix111 ht,col_mix111 ht]
  unfold base111 slope111 mix111 change111 product111
  congr 1
  ring

theorem both_mass_good111 (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hb : GoodCell t ε b) (hε : ε ≤ 1) (hq : (12:ℝ) ≤ q) :
    1/2 ≤ bothMass111 (mix111 t u) b ∧
    0 ≤ 1-bothMass111 (mix111 t u) b ∧ 1-bothMass111 (mix111 t u) b ≤ 6/q := by
  have hm := mix_law111 ht hu
  have hp : 0 < (q:ℝ) := by linarith
  have h₀ : 0 < (q:ℝ)-1 := by linarith
  have hh : 1-bothMass111 (mix111 t u) b ≤ 6/q := by
    rw [bothMass111,row_mix111 ht,col_mix111 ht]
    have h₁ : lineRow t b.1 ≤ 3/(q:ℝ) := by
      apply le_of_mul_le_mul_left _ h₀
      rw [←mul_div_assoc,le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb.row).2 hp.le,
        mul_le_mul_of_nonneg_left hε hp.le,hq]
    have h₂ : lineCol t b.2 ≤ 3/(q:ℝ) := by
      apply le_of_mul_le_mul_left _ h₀
      rw [←mul_div_assoc,le_div_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb.col).2 hp.le,
        mul_le_mul_of_nonneg_left hε hp.le,hq]
    linarith only [h₁,h₂,hm.nn b,show 6/(q:ℝ) = 2*(3/q) by ring]
  have hv : 6/(q:ℝ) ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  exact ⟨by linarith only [hh,hv],sub_nonneg.mpr (both_mass_bounds111 hm b).2,hh⟩

/-- The error from the one fewer draw is at most twice the removed mass.
The error in the other direction is quadratic in the removed mass. -/
theorem power_exp111 {m : ℝ} (hl : 1/2 ≤ m) (hh : m ≤ 1) (d : ℕ) :
    (1-2*((d:ℝ)+1)*(1-m)^2)*exp (((d:ℝ)+1)*(m-1)) ≤ m^d ∧
    m^d ≤ (1+2*(1-m))*exp (((d:ℝ)+1)*(m-1)) := by
  have hm : 0 < m := by linarith
  have hi : m⁻¹ ≤ 1+2*(1-m) := by
    rw [←one_div,div_le_iff₀ hm]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]
  constructor
  · have hx := log_le_sub_one_of_pos (inv_pos.mpr hm)
    rw [log_inv] at hx
    have h₁ := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hh)
    rw [sub_mul,one_mul,mul_inv_cancel₀ hm.ne'] at h₁
    have hb : m-1-2*(1-m)^2 ≤ log m := by linarith only [hx,h₁]
    let z := -2*((d:ℝ)+1)*(1-m)^2
    have hz : 1-2*((d:ℝ)+1)*(1-m)^2 ≤ exp z := by
      have h := add_one_le_exp z
      unfold z at h
      linarith only [h]
    refine (mul_le_mul_of_nonneg_right hz (exp_pos _).le).trans ?_
    rw [← exp_add,←le_log_iff_exp_le (pow_pos hm d),log_pow]
    unfold z
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) d),
      sq_nonneg (1-m),hh]
  have hb : m^(d+1) ≤ exp (((d:ℝ)+1)*(m-1)) := by
    rw [← log_le_log_iff (pow_pos hm _) (exp_pos _),log_pow,Nat.cast_succ,log_exp]
    exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hm) (by positivity)
  calc
    m^d = m⁻¹*m^(d+1) := by rw [pow_succ',inv_mul_cancel_left₀ hm.ne']
    _ ≤ _ := mul_le_mul hi hb (pow_nonneg hm.le _) (by linarith)

theorem both_power_good111 (ht : Law t) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hb : GoodCell t ε b) (hε : ε ≤ 1) (hq : (12:ℝ) ≤ q) (d : ℕ) :
    let E := exp (base111 (d+1) t b + u*slope111 (d+1) t b)
    (1-72*((d:ℝ)+1)/(q:ℝ)^2)*E ≤ bothMass111 (mix111 t u) b ^ d ∧
    bothMass111 (mix111 t u) b ^ d ≤ (1+12/(q:ℝ))*E := by
  obtain ⟨hl,h₀,h₁⟩ := both_mass_good111 ht hu hb hε hq
  have hh := (both_mass_bounds111 (mix_law111 ht hu) b).2
  obtain ⟨hlo,hhi⟩ := power_exp111 hl hh d
  dsimp only
  rw [both_exp111 ht,Nat.cast_succ]
  refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) hlo,
    hhi.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)⟩
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2)
      (show 0 ≤ 2*((d:ℝ)+1) by positivity)
    refine sub_le_sub le_rfl (h.trans_eq ?_)
    ring
  linarith only [h₁,show 12/(q:ℝ) = 2*(6/(q:ℝ)) by ring]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.both_exp111
#print axioms PaperB.Overlap107.both_mass_good111
#print axioms PaperB.Overlap107.power_exp111
#print axioms PaperB.Overlap107.both_power_good111
