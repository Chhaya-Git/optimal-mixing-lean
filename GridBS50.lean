module
public import ScaleBS50

@[expose] public section

/-! Geometric weights count the integer points in a Euclidean ball. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 SlotsBF50 EnsembleY50 RangeF50
namespace GridBS50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w σ : ℝ} {i j : ℤ}

abbrev Label (k : ℕ) := Bool × Fin (k+1)

def val (a : Label k) := CodeBP50.sign a.1 * a.2.val

lemma limit (a : Label k) : |val a| ≤ k := by
  rw [val,abs_mul,show |CodeBP50.sign a.1|=1 by unfold CodeBP50.sign;split <;>simp,one_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.le_of_lt_succ a.2.isLt

lemma geom (k : ℕ) : (∑ i ∈ Finset.range k, exp (-(i:ℝ)/32)) ≤ 33 := by
  let x := exp (-(1:ℝ)/32)
  have h : 0 < x := exp_pos _
  have he : x ≤ 32/33 := by
    rw [show x = (exp (1/32))⁻¹ by unfold x;rw [← exp_neg];congr 1;ring]
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp ((1:ℝ)/32)]
  have hi (i : ℕ) : exp (-(i:ℝ)/32) = x^i := by
    unfold x
    rw [← exp_nat_mul]
    congr 1;ring
  simp only [hi]
  apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
  linarith only [he,geom_sum_mul x k,pow_nonneg h.le k]

lemma rate (k : ℕ) : (∑ a : Label k, exp (-|val a|/32)) ≤ exp (17/4) := by
  have hi (i : Bool) : |CodeBP50.sign i|=1 := by cases i <;>simp [CodeBP50.sign]
  rw [Fintype.sum_prod_type]
  simp only [val,abs_mul,hi,one_mul,show ∀ j : ℕ, |(j:ℝ)|=j from fun j => abs_of_nonneg (Nat.cast_nonneg _),sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_bool,Nat.cast_ofNat]
  rw [Fin.sum_univ_eq_sum_range (fun i => exp (-(i:ℝ)/32)) (k+1)]
  refine (mul_le_mul_of_nonneg_left (geom _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [show (17:ℝ)/4=4*1+1/4 by norm_num,exp_add,show (4:ℝ)*1=(↑(4:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
  exact le_trans (by norm_num : (2:ℝ)*33 ≤ 2.7182818283^4*(1/4+1))
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 4)
      (add_one_le_exp _) (by norm_num) (by positivity))

lemma payment (he : energy g ≤ 1024*Fintype.card V) :
    mass g ≤ 32*Fintype.card V := by
  have h := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (|g i|-32))
  simp only [sub_sq,sq_abs,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_const,
    card_univ,nsmul_eq_mul] at h
  unfold mass
  unfold energy at he
  linarith only [h,he]

theorem count (V : Type*) [Fintype V] (k : ℕ) :
    (∑ w : V → Label k, exp (-mass (val ∘ w)/32)) ≤ exp (Fintype.card V*(17/4)) := by
  have hi (w : V → Label k) : exp (-mass (val ∘ w)/32) =
      ∏ i, exp (-|val (w i)|/32) := by
    rw [mass,← sum_neg_distrib,sum_div,Real.exp_sum]
    rfl
  simp only [hi]
  rw [DrawO50.factor (fun _ : V => fun t : Label k => exp (-|val t|/32)),prod_const,card_univ,exp_nat_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (rate k) _

end GridBS50
#print axioms GridBS50.count
