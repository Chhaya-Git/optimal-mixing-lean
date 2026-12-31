module
public import Preimage52

@[expose] public section

/-! First two lift identities, with counting measure on the colouring space. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Rates49
namespace Lift52
set_option maxHeartbeats 1300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
open Cells51 Moves49

variable {u b W : ℝ} (f : LState G L → ℝ)

omit [Fintype C] in
lemma rate_pos (hb : 0 < b) (x : V) (s : LState G L) : 0 < actRate b x s :=
  one_div_pos.mpr (hb.trans_le (le_max_left _ _))

omit [Fintype C] in
lemma lower (hb : 0 < b) (h : b ≤ u) (x : V) (s : LState G L) :
    rate u x s ≤ actRate b x s :=
  one_div_le_one_div_of_le (hb.trans_le (le_max_left _ _))
    (max_le_max h (sub_le_self _ zero_le_one))

lemma upper (hb : 0 < b) (hb1 : 1 ≤ b) (hw : 2 ≤ W) (h : u ≤ W * b) (x : V) (s : LState G L) :
    actRate b x s ≤ W * rate u x s := by
  let a : ℝ := (act L s x).card
  have ha : 0 < a := Rates49.size s x
  have h₁ : 0 < max b (a-1) := hb.trans_le (le_max_left _ _)
  have h₂ : 0 < max u a := ha.trans_le (le_max_right _ _)
  have hw' : 0 ≤ W := by linarith
  unfold rate actRate
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ h₁ h₂,one_mul]
  refine max_le (h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hw')) ?_
  change a ≤ W * max b (a-1)
  apply le_trans _ (mul_le_mul_of_nonneg_right hw h₁.le)
  linarith [le_max_left b (a-1), le_max_right b (a-1)]

def J (u : ℝ) (i : C) (s : LState G L) :=
  ∑ x, ∑ y ∈ G.nb x, v f u s i x * v f u s i y

def E (u b : ℝ) (i : C) (s : LState G L) :=
  ∑ x, v f u s i x ^ 2 / actRate b x s

theorem sum_J (u : ℝ) : ∑ i, ∑ s, J f u i s = Moment50.conflict u f := by
  rw [sum_comm,Cells51.decomp]
  rfl

theorem sum_E (hb : 0 < b) (h : b ≤ u) :
    ∑ i, ∑ s, E f u b i s ≤ energy u f := by
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  unfold E
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  simp_rw [sq (v f u s _ x)]
  rw [← sum_div,ip,sum_div]
  refine sum_le_sum fun t ht => ?_
  rw [sum_eq_single_of_mem t ht]
  · simp only [ite_true, Moment50.cross]
    rw [div_le_iff₀ (rate_pos hb x s)]
    have h' := mul_le_mul_of_nonneg_left (lower hb h x s)
      (mul_nonneg (nn u x s) (sq_nonneg (f t - f s)))
    linarith only [h']
  · intro r hr e
    have hn : t.1.val x ≠ r.1.val x := fun eq =>
      e (same_colour ((mem_choices x s t).mp ht) ((mem_choices x s r).mp hr) eq).symm
    exact ite_eq_right hn

lemma residual_nn (hb : 0 < b) (i : C) (t : LState G L) : 0 ≤ residual i b t := by
  have h : frame i t t := rfl
  have k := kernel_nn i hb t t
  rw [kernel_eq b h] at k
  simpa [moved,weight] using k

def av (b : ℝ) (i : C) (t : LState G L) (g : LState G L → ℝ) :=
  ∑ I : {I : Finset V // good i t I}, weight b t I.1 * g (source i t I.1 I.2)

theorem sum_av (i : C) (b : ℝ) (g : LState G L → ℝ) :
    ∑ t, residual i b t * av b i t g = ∑ s, g s := by
  simp_rw [av,← disintegrate]
  rw [sum_comm]
  simp_rw [← sum_mul,stochastic,one_mul]

end Lift52
#print axioms Lift52.sum_E
#print axioms Lift52.sum_av
