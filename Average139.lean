module
public import Main137

@[expose] public section

/-! Comparing averages on two lists. Match common colours with mass
one over the larger list size. Only the remaining mass pays the extra cost. -/
noncomputable section
namespace PaperB.Overlap107
open Finset
variable {C : Type} [DecidableEq C]

private theorem upper139 (S T : Finset C) (f g : C → ℝ) {B L k m : ℝ}
    (hL : 0 ≤ L) (hm : 0 < m) (ht : m ≤ T.card) (h : (T.card:ℝ) ≤ S.card)
    (he : ((S \ T).card:ℝ) ≤ k)
    (hc : ∀ i ∈ S, i ∈ T → f i - g i ≤ B)
    (ha : ∀ i ∈ S, ∀ j ∈ T, f i - g j ≤ B+L) :
    (∑ i ∈ S, f i)/S.card - (∑ j ∈ T, g j)/T.card ≤ B+L*(k/m) := by
  have ht' := hm.trans_le ht
  have hs' := ht'.trans_le h
  have hn : T.Nonempty := card_pos.mp (by exact_mod_cast ht')
  obtain ⟨a,haT,hmin⟩ := exists_min_image T g hn
  have H : (∑ i ∈ S, (f i - B - g a)) ≤
      ∑ i ∈ S, if i ∈ T then g i - g a else L := by
    refine sum_le_sum fun i hi => ?_
    split
    · rename_i hT
      linarith only [hc i hi hT]
    · linarith only [ha i hi a haT]
  rw [sum_ite, filter_mem_eq_inter,
    show S.filter (fun i => i ∉ T) = S \ T by ext; simp,
    sum_const,nsmul_eq_mul] at H
  have hnng (i : C) (hi : i ∈ T) : 0 ≤ g i - g a := sub_nonneg.mpr (hmin i hi)
  have ht₀ := sum_nonneg hnng
  have hgt : (∑ i ∈ S ∩ T, (g i - g a)) ≤ ∑ i ∈ T, (g i - g a) :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i hi _ => hnng i hi)
  have HE := (div_le_div_of_nonneg_right (H.trans
    (add_le_add hgt (mul_le_mul_of_nonneg_right he hL))) hs'.le)
  rw [add_div] at HE
  have hk := (Nat.cast_nonneg _).trans he
  have HH := HE.trans (add_le_add (div_le_div_of_nonneg_left ht₀ ht' h)
    (div_le_div_of_nonneg_left (mul_nonneg hk hL) hm (ht.trans h)))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ ht'.ne',mul_div_cancel_left₀ _ hs'.ne'] at HH
  rw [mul_comm k L,mul_div_assoc] at HH
  linarith only [HH]

private theorem larger139 (S T : Finset C) (f g : C → ℝ) {B L k m : ℝ}
    (hL : 0 ≤ L) (hm : 0 < m) (ht : m ≤ T.card) (h : (T.card:ℝ) ≤ S.card)
    (he : ((S \ T).card:ℝ) ≤ k)
    (hc : ∀ i ∈ S, i ∈ T → |f i - g i| ≤ B)
    (ha : ∀ i ∈ S, ∀ j ∈ T, |f i - g j| ≤ B+L) :
    |(∑ i ∈ S, f i)/S.card - (∑ j ∈ T, g j)/T.card| ≤ B+L*(k/m) := by
  refine abs_le.mpr ⟨?_,upper139 S T f g hL hm ht h he
    (fun i hi hT => (abs_le.mp (hc i hi hT)).2)
    (fun i hi j hj => (abs_le.mp (ha i hi j hj)).2)⟩
  have hh := upper139 S T (fun i => -f i) (fun i => -g i) (B := B) hL hm ht h he
    (fun i hi hT => by linarith only [(abs_le.mp (hc i hi hT)).1])
    (fun i hi j hj => by linarith only [(abs_le.mp (ha i hi j hj)).1])
  simp only [sum_neg_distrib,neg_div] at hh
  linarith only [hh]

theorem average139 (S T : Finset C) (f g : C → ℝ) {B L k m : ℝ}
    (hL : 0 ≤ L) (hm : 0 < m) (hs : m ≤ S.card) (ht : m ≤ T.card)
    (he : ((S \ T).card:ℝ) ≤ k) (he' : ((T \ S).card:ℝ) ≤ k)
    (hc : ∀ i ∈ S, i ∈ T → |f i - g i| ≤ B)
    (ha : ∀ i ∈ S, ∀ j ∈ T, |f i - g j| ≤ B+L) :
    |(∑ i ∈ S, f i)/S.card - (∑ j ∈ T, g j)/T.card| ≤ B+L*(k/m) := by
  rcases le_total (T.card:ℝ) S.card with h | h
  · exact larger139 S T f g hL hm ht h he hc ha
  rw [abs_sub_comm]
  exact larger139 T S g f hL hm hs h he'
    (fun i hi hS => (abs_sub_comm _ _).trans_le (hc i hS hi))
    (fun i hi j hj => (abs_sub_comm _ _).trans_le (ha j hj i hi))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.average139
