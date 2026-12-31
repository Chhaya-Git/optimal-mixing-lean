module
public import Histogram115

@[expose] public section

/-! A vertex carries a source label and a word of neighbour labels.
Condition on the source by dividing the joint mass by its marginal.
At an unused source all conditional entries are zero. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {V A B : Type} [Fintype V] [Nonempty V] [Fintype A] [Fintype B] {d : ℕ}

def centre115 (f : V → A × (Fin d → A)) : A → ℝ :=
  emp115 (fun v => (f v).1)

def words115 (f : V → A × (Fin d → A)) (a : A) (z : Fin d → A) :=
  emp115 f (a,z) / centre115 f a

def ports115 (f : V → A × (Fin d → A)) (s : V × Fin d) : A × A :=
  ((f s.1).1,(f s.1).2 s.2)

omit [Fintype A] [Nonempty V] in
theorem emp_observed115 (f : V → A) (a : A) (ha : 0 < emp115 f a) :
    ∃ v, f v = a := by
  have h : 0 < hist115 f a := by
    by_contra! hn
    rw [emp115,Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_div] at ha
    exact (lt_irrefl _ ha).elim
  obtain ⟨v,hv⟩ := card_pos.mp h
  exact ⟨v,(mem_filter.mp hv).2⟩

omit [Fintype B] in
theorem empirical_map115 (f : V → A) (g : A → B) (b : B) :
    emp115 (fun v => g (f v)) b = ∑ a, if g a = b then emp115 f a else 0 := by
  have h := empirical_avg115 f (fun a => if g a = b then 1 else 0)
  simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_ite,mul_zero] at h
  rw [emp115,div_eq_iff (by positivity : (Fintype.card V:ℝ) ≠ 0),mul_comm]
  simpa only [hist115,←sum_filter] using h

theorem entropy_chain115 (p : A → ℝ) (P : A → B → ℝ) (y : A × B → ℝ)
    (h : ∀ a b, y (a,b) = p a * P a b) (hm : ∀ a, ∑ b, y (a,b) = p a) :
    entropy y = entropy p + ∑ a, p a * entropy (P a) := by
  have he (a : A) (b : B) : y (a,b) * log (y (a,b)) =
      y (a,b) * log (p a) + p a * (P a b * log (P a b)) := by
    rw [h]
    by_cases h₁ : p a = 0
    · simp [h₁]
    by_cases h₂ : P a b = 0
    · simp [h₂]
    rw [log_mul h₁ h₂]
    ring
  unfold entropy
  rw [Fintype.sum_prod_type]
  simp_rw [he]
  simp only [sum_add_distrib,←sum_mul,←mul_sum,hm,mul_neg,sum_neg_distrib]
  ring

variable (f : V → A × (Fin d → A))

theorem centre_law115 : Law (centre115 f) := empirical_law115 _

theorem joint_sum115 (a : A) : ∑ z, emp115 f (a,z) = centre115 f a := by
  have h := empirical_map115 f Prod.fst a
  rw [Fintype.sum_prod_type,sum_comm] at h
  simpa [centre115] using h.symm

theorem joint_eq115 (a : A) (z : Fin d → A) :
    emp115 f (a,z) = centre115 f a * words115 f a z := by
  unfold words115
  rcases (centre_law115 f).nn a |>.eq_or_lt with h|h
  · rw [←h,zero_mul]
    exact le_antisymm ((single_le_sum (f:=fun w => emp115 f (a,w))
      (fun _ _ => (empirical_law115 f).nn _) (mem_univ z)).trans_eq
        ((joint_sum115 f a).trans h.symm)) ((empirical_law115 f).nn _)
  exact (mul_div_cancel₀ _ h.ne').symm

theorem words_law115 (a : A) (ha : 0 < centre115 f a) : Law (words115 f a) := by
  refine ⟨fun z => div_nonneg ((empirical_law115 f).nn _) ha.le,?_⟩
  unfold words115
  rw [←sum_div,joint_sum115,div_self ha.ne']

theorem words_support115 {E : A → (Fin d → A) → Prop}
    (he : ∀ v, E (f v).1 (f v).2) (a : A) (z : Fin d → A)
    (hz : 0 < words115 f a z) : E a z := by
  have h : 0 < emp115 f (a,z) := by
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn ((centre_law115 f).nn a))) hz
  obtain ⟨v,hv⟩ := emp_observed115 f _ h
  simpa only [hv] using he v

theorem joint_entropy115 :
    entropy (emp115 f) = entropy (centre115 f) +
      ∑ a, centre115 f a * entropy (words115 f a) :=
  entropy_chain115 _ _ _ (joint_eq115 f) (joint_sum115 f)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.empirical_map115
#print axioms PaperB.Overlap107.entropy_chain115
#print axioms PaperB.Overlap107.centre_law115
#print axioms PaperB.Overlap107.joint_sum115
#print axioms PaperB.Overlap107.joint_eq115
#print axioms PaperB.Overlap107.words_law115
#print axioms PaperB.Overlap107.words_support115
#print axioms PaperB.Overlap107.joint_entropy115
