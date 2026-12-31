module
public import MassTransfer115

@[expose] public section

/-! A source histogram maximizes class mass for its own empirical law.
The change of one letter improves the mass strictly at any other
positive class with maximal mass. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {I A : Type} [Fintype I] [Fintype A]

theorem hist_surplus115 {f g : I → A} (h : table115 f ≠ table115 g) :
    ∃ a, hist115 f a < hist115 g a := by
  have ht (z : I → A) : ∑ a, (hist115 z a:ℝ) = Fintype.card I := by
    simpa using (empirical_sum115 z (fun _ => 1)).symm
  by_contra! hall
  apply h
  refine table_iff_hist115.mpr fun a => ?_
  by_contra he
  have hs : ∑ b, (hist115 g b:ℝ) < ∑ b, (hist115 f b:ℝ) :=
    sum_lt_sum (fun b _ => Nat.cast_le.mpr (hall b))
      ⟨a,mem_univ _,Nat.cast_lt.mpr (lt_of_le_of_ne (hall a) (Ne.symm he))⟩
  rw [ht,ht] at hs
  exact (lt_irrefl _ hs)

variable [Nonempty I]

omit [Fintype A] in
theorem transfer_strict115 {f g : I → A} {a b : A}
    (ha : hist115 f a < hist115 g a) (hb : hist115 g b < hist115 f b) :
    ((hist115 g b:ℝ)+1)*emp115 f a < (hist115 g a:ℝ)*emp115 f b := by
  have hb' : (hist115 g b:ℝ)+1 ≤ (hist115 f b:ℝ) := by exact_mod_cast hb
  have ha' : (hist115 f a:ℝ) < (hist115 g a:ℝ) := Nat.cast_lt.mpr ha
  have hpos : 0 < (hist115 f b:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold emp115
  rw [←mul_div_assoc,←mul_div_assoc]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_right hb' (by positivity)).trans_lt
    ((mul_comm _ _).trans_lt (mul_lt_mul_of_pos_right ha' hpos))

theorem type_mode115 (f : I → A) {g : I → A} (hp : 0 < typeMass115 (emp115 f) g)
    (hm : ∀ h : I → A, typeMass115 (emp115 f) h ≤ typeMass115 (emp115 f) g) :
    table115 g = table115 f := by
  by_contra he
  obtain ⟨a,ha⟩ := hist_surplus115 (Ne.symm he)
  obtain ⟨b,hb⟩ := hist_surplus115 he
  have hne : a ≠ b := by intro h; subst b; omega
  have hpos : 0 < hist115 g a := by omega
  obtain ⟨j,hj⟩ := card_pos.mp hpos
  have hg : g j = a := (mem_filter.mp hj).2
  have h₁ := transfer_mass115 (empirical_law115 f) hg b hne
  have h₂ := mul_le_mul_of_nonneg_right (hm (switch115 j a b g)) (show
    0 ≤ ((hist115 g b:ℝ)+1)*emp115 f a from
      mul_nonneg (by positivity) ((empirical_law115 f).nn _))
  exact (not_lt_of_ge (h₁.trans h₂)) (mul_lt_mul_of_pos_left (transfer_strict115 ha hb) hp)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.hist_surplus115
#print axioms PaperB.Overlap107.transfer_strict115
#print axioms PaperB.Overlap107.type_mode115
