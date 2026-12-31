module
public import PriceG50

@[expose] public section

/-! Uniformly rare predictions bound the cost of an empirical
failure. The test itself does not depend on any global event. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Fibre44 Redraw48 Copy50
open Draw44 (expect)
namespace TransferG50
set_option maxHeartbeats 1600000
variable {Ω I B : Type*} [Fintype Ω] [Fintype I] {a b : ℝ}

def flagged (L : Ω → B) (Y : Ω → Prop) (a : ℝ) (s : Ω) :=
  Y s ∧ (redraw L).hit Y s ≤ a

lemma flag (L : Ω → B) (Y : Ω → Prop) (ha : 0 ≤ a) (s : Ω) :
    (redraw L).hit (flagged L Y a) s ≤ a := by
  by_cases h : (redraw L).hit Y s ≤ a
  · exact (Marked44.hit_mono _ (fun _ he => he.1) s).trans h
  refine le_trans (b:=0) (le_of_eq (sum_eq_zero fun t _ => ?_)) ha
  by_cases he : L t = L s
  · have ht : ¬flagged L Y a t := fun ht =>
      h ((Copy50.const L (fun t => ind (Y t)) he).symm.trans_le ht.2)
    rw [ind_neg ht,mul_zero]
  rw [redraw_P,ind_neg he,zero_div,zero_mul]

lemma cost (L : Ω → B) (Y : Ω → Prop) (F : Ω → ℝ)
    (h : ∀ s, (redraw L).hit Y s ≤ a) :
    part F Y ≤ 2*(a*normSq F) + 2*condVar (redraw L) F := by
  refine (Copy50.transfer L F (Copy50.indicator Y)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl)
  rw [mul_comm,normSq,sum_mul]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (sq_nonneg _)

theorem test (L : I → Ω → B) (Y : I → Ω → Prop) (J K : Ω → Prop)
    (h : ∀ v s, (redraw (L v)).hit (Y v) s ≤ a)
    (hb : 0 ≤ b) (hk : ∀ s, J s → ¬K s → b ≤ ∑ v, ind (Y v s)) (F : Ω → ℝ) :
    b * part F (fun s => ¬K s) ≤ b * part F (fun s => ¬J s) +
      2 * (Fintype.card I * a * normSq F) + 2 * ∑ v, condVar (redraw (L v)) F := by
  have h1 (s : Ω) : b * ind (¬K s) ≤ b * ind (¬J s) + (∑ v, ind (Y v s)) := by
    have hn : 0 ≤ ∑ v, ind (Y v s) := sum_nonneg fun _ _ => ind_nonneg _
    by_cases he : J s
    · rw [ind_neg (not_not.mpr he),mul_zero,zero_add]
      by_cases hf : K s
      · rw [ind_neg (not_not.mpr hf),mul_zero]; exact hn
      rw [ind_pos hf,mul_one]
      exact hk s he hf
    rw [ind_pos he,mul_one]
    exact (mul_le_of_le_one_right hb (Copy50.indicator (fun s => ¬K s) s).2).trans (le_add_of_nonneg_right hn)
  have h2 := sum_le_sum (s:=univ) fun s _ => mul_le_mul_of_nonneg_left (h1 s) (sq_nonneg (F s))
  have h3 := sum_le_sum (s:=univ) fun v _ => cost (L v) (Y v) F (h v)
  simp only [mul_add,mul_left_comm (F _^2) b,sum_add_distrib,← mul_sum] at h2
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h3
  simp only [part] at h3
  rw [sum_comm] at h3
  simp only [← mul_sum] at h3
  unfold part
  linarith only [h2,h3]

end TransferG50
#print axioms TransferG50.test
