module
public import MissU50

@[expose] public section

/-! The chance of obtaining a specified colour is at least its
availability probability divided by one plus the mean available
list length. This also permits the neighbour skip rule. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Marked44
open Draw44 (expect)
namespace JensenU50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {A : Finset V} {v : V} {m : ℕ}

lemma tangent (s : LState G L) (v : V) (i : C) (a : ℝ) :
    2*a * ind (i ∈ act L s v) ≤ a^2 * (Branch50.draw s v).p i +
      ((act L s v).card:ℝ) * ind (i ∈ act L s v) := by
  rw [Branch50.draw,Draw44.unif_p]
  have h := Rates49.size s v
  by_cases hi : i ∈ act L s v
  · rw [ind_pos hi,ite_eq_left (show i ∈ eff L 0 s v by rwa [Atom50.eff0]),
      Atom50.eff0,mul_one,mul_one]
    field_simp
    linarith only [sq_nonneg (a - ((act L s v).card:ℝ))]
  rw [ind_neg hi,mul_zero,mul_zero,add_zero]
  split_ifs <;> positivity

lemma joint (hi : Indep G A) (hv : A ⊆ G.nb v) (s : LState G L) (m : ℕ) (i j : C) :
    expect (experiment L A m) (fun t => ind (j ∈ act L t v) * ind (i ∈ act L t v)) s ≤
      Xm L m A s v j * Xm L m A s v i + (if i = j then Xm L m A s v i else 0) := by
  rw [expect_act L m hi hv s (fun T => ind (j ∈ T) * ind (i ∈ T))]
  by_cases he : i = j
  · subst j
    have h (T : Finset C) : ind (i ∈ T) * ind (i ∈ T) = ind (i ∈ T) := by
      unfold ind; split_ifs <;> norm_num
    rw [funext h,run_ind,ite_eq_left rfl]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  rw [ite_eq_right he,add_zero]
  exact MissU50.joint (Ne.symm he) _ _

lemma product (hi : Indep G A) (hv : A ⊆ G.nb v) (s : LState G L) (m : ℕ) (i : C) :
    expect (experiment L A m) (fun t => ((act L t v).card:ℝ) * ind (i ∈ act L t v)) s ≤
      (Z L m A s v + 1) * Xm L m A s v i := by
  have he (t : LState G L) : ((act L t v).card:ℝ) = ∑ j, ind (j ∈ act L t v) := by
    refine Eq.trans ?_ (mass_eq_card (fun j => j ∈ act L t v)).symm
    apply congrArg (fun A : Finset C => (A.card:ℝ))
    ext j
    simp
  simp only [Draw44.expect,he,sum_mul,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun j _ => joint hi hv s m i j).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,sum_Xm,sum_ite_eq,ite_eq_left (mem_univ i)]
  ring

theorem lower (hi : Indep G A) (hv : A ⊆ G.nb v) (s : LState G L) (m : ℕ) (i : C) :
    Xm L m A s v i ≤ (Z L m A s v + 1) *
      expect (experiment L A m) (fun t => (Branch50.draw t v).p i) s := by
  let X := experiment (G:=G) L A m
  let a := Z L m A s v + 1
  have h0 : 0 < a := add_pos_of_nonneg_of_pos (Z_nonneg L m s v) zero_lt_one
  have h := Copy50.mono X (fun t => tangent t v i a) s
  simp only [Draw44.expect,mul_add,sum_add_distrib,mul_left_comm (X.P s _) (2*a),
    mul_left_comm (X.P s _) (a^2), ← mul_sum] at h
  change 2*a*X.hit (fun t => i ∈ act L t v) s ≤ a^2 * expect X (fun t => (Branch50.draw t v).p i) s +
    expect X (fun t => ((act L t v).card:ℝ) * ind (i ∈ act L t v)) s at h
  unfold X at h
  rw [hit_mem_act L m hi hv] at h
  apply le_of_mul_le_mul_left _ h0
  unfold a at *
  linarith only [h,product hi hv s m i]

end JensenU50
#print axioms JensenU50.product
#print axioms JensenU50.lower
