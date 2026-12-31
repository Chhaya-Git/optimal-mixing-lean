module
public import Main114

@[expose] public section

/-! Finite types of assignments. The upper estimate uses the empirical
product measure and has no Stirling error. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {I A : Type} [Fintype I] [Fintype A]

def hist115 (f : I → A) (a : A) : ℕ := (univ.filter fun i => f i = a).card

def emp115 (f : I → A) (a : A) := (hist115 f a:ℝ) / Fintype.card I

omit [Fintype A] in
theorem hist_bound115 (f : I → A) (a : A) : hist115 f a ≤ Fintype.card I :=
  card_le_univ _

theorem empirical_sum115 (f : I → A) (g : A → ℝ) :
    (∑ i, g (f i)) = ∑ a, (hist115 f a:ℝ) * g a := by
  simp only [hist115,←nsmul_eq_mul,←sum_const, sum_filter]
  rw [sum_comm]
  simp

theorem empirical_avg115 [Nonempty I] (f : I → A) (g : A → ℝ) :
    (∑ i, g (f i)) = (Fintype.card I:ℝ) * ∑ a, emp115 f a * g a := by
  have hp : (Fintype.card I:ℝ) ≠ 0 := by positivity
  rw [empirical_sum115 f,mul_sum]
  simp only [emp115,←mul_assoc,mul_div_cancel₀ _ hp]

theorem empirical_law115 [Nonempty I] (f : I → A) : Law (emp115 f) := by
  refine ⟨fun a => by unfold emp115; positivity,?_⟩
  have h := empirical_avg115 f (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact mul_left_cancel₀ (show (Fintype.card I:ℝ) ≠ 0 by positivity)
    (h.symm.trans (mul_one _).symm)

omit [Fintype A] in
theorem empirical_pos115 [Nonempty I] (f : I → A) (i : I) : 0 < emp115 f (f i) := by
  have h : 0 < hist115 f (f i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  unfold emp115
  positivity

theorem empirical_weight115 [Nonempty I] (f : I → A) :
    (∏ i, emp115 f (f i)) = exp (-(Fintype.card I:ℝ) * entropy (emp115 f)) := by
  have h := empirical_avg115 f (fun a => log (emp115 f a))
  rw [show -(Fintype.card I:ℝ) * entropy (emp115 f) =
      ∑ i, log (emp115 f (f i)) by rw [h,entropy,neg_mul_neg],Real.exp_sum]
  exact prod_congr rfl fun i _ => (exp_log (empirical_pos115 f i)).symm

theorem type_bound115 [Nonempty I] {s : Finset (I → A)} {p : A → ℝ}
    (hp : Law p) (h : ∀ f ∈ s, emp115 f = p) :
    (s.card:ℝ) ≤ exp ((Fintype.card I:ℝ) * entropy p) := by
  have hw (f : I → A) (hf : f ∈ s) :
      (∏ i, p (f i)) = exp (-(Fintype.card I:ℝ) * entropy p) := by
    rw [←h f hf]
    exact empirical_weight115 f
  have hle := sum_le_sum_of_subset_of_nonneg (f:=fun f : I → A => ∏ i, p (f i))
    (subset_univ s) (fun f _ _ => prod_nonneg fun i _ => hp.nn _)
  rw [sum_congr rfl hw,sum_const,nsmul_eq_mul,←Fintype.prod_sum (fun _ : I => p)] at hle
  simp only [hp.total,prod_const_one,neg_mul,exp_neg,←div_eq_mul_inv] at hle
  simpa using (div_le_iff₀ (exp_pos _)).mp hle

omit [Fintype A] in
def table115 (f : I → A) (a : A) : Fin (Fintype.card I+1) :=
  ⟨hist115 f a,Nat.lt_succ_of_le (hist_bound115 f a)⟩

omit [Fintype A] in
theorem same_table115 {f g : I → A} (h : table115 f = table115 g) :
    emp115 f = emp115 g := by
  funext a
  have he : hist115 f a = hist115 g a := congrArg Fin.val (congrFun h a)
  rw [emp115,emp115,he]

theorem number_tables115 (s : Finset (I → A)) :
    (s.image table115).card ≤ (Fintype.card I + 1) ^ Fintype.card A := by
  simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ (s.image table115)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.number_tables115
#print axioms PaperB.Overlap107.empirical_avg115
#print axioms PaperB.Overlap107.empirical_law115
#print axioms PaperB.Overlap107.empirical_weight115
#print axioms PaperB.Overlap107.type_bound115
