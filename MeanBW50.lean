module
public import CenterBW50
public import ScoreBV50

@[expose] public section

/-! The difference between the outside and global centres is a small centred cut. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace MeanBW50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open ScoreBV50 SpikesBV50 CenterBW50 TallBU50

lemma form_rows (G : Network V) (r : ℝ) (g f : V → ℝ) :
    form G r g f = ∑ x, g x*(row G f x - r*∑ i, f i) := by
  rw [FormBO50.decompose,Star53.edges]
  simp only [row,← mul_sum,mul_sub,sum_sub_distrib,← sum_mul]
  ring

lemma all (hr : ∀ x, (G.nb x).card=d) (hn : 0 < (Fintype.card V:ℝ)) (f : V → ℝ) :
    ∑ x, (row G f x - d/(Fintype.card V:ℝ)*∑ i, f i) = 0 := by
  have hs : ∑ x, row G f x = (d:ℝ)*∑ i, f i := by
    have he := PolarBS50.comm G 0 (fun _ => 1) f
    rw [FormBO50.decompose,FormBO50.decompose,Star53.edges,Star53.edges] at he
    simpa only [row,zero_mul,sub_zero,one_mul,mul_one,sum_const,nsmul_eq_mul,hr,
      ← mul_sum] using he
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,hs,
    ← mul_assoc,mul_div_cancel₀ _ hn.ne',sub_self]

lemma center (hr : ∀ x, (G.nb x).card=d) (hn : 0 < (Fintype.card V:ℝ)) (f : V → ℝ)
    (hx : 0 < ((zeros f).card:ℝ)) :
    (zeros f).card * (avg G (zeros f) f - d/(Fintype.card V:ℝ)*∑ i, f i) =
      -form G (d/(Fintype.card V:ℝ)) (mark f) f := by
  let r := (d:ℝ)/Fintype.card V
  let M := (fun x => row G f x-r*∑ i, f i)
  have he : ∑ x, M x = 0 := all hr hn f
  have ht : (∑ x ∈ zeros f, M x) + form G r (mark f) f = 0 := by
    rw [form_rows,zeros,sum_filter,← sum_add_distrib]
    conv => rhs;rw [← he]
    refine sum_congr rfl fun x _ => ?_
    unfold mark M
    split <;>simp
  rw [avg,mul_sub,mul_div_cancel₀ _ hx.ne']
  unfold M at ht
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at ht
  exact eq_neg_of_add_eq_zero_left ht

theorem small (H : Range (Fintype.card V) d q ℓ) (hb : CodeBP50.event d ℓ G)
    (W : Spike f d ℓ) :
    ℓ^6*|form G (d/(Fintype.card V:ℝ)) (mark f) f| ≤ √(d:ℝ)*Fintype.card V := by
  obtain ⟨k,hk,ht,hu,hh,hr⟩ := CenterBW50.large H
  have hp (x : V) : |mark f x| ≤ 1 := by
    rw [abs_of_nonneg (mark_bounds _ _).1]
    exact (mark_bounds _ _).2
  have hs (x : V) (hx : f x ≠ 0) : 1 ≤ |f x| :=
    (one_le_pow₀ (by linarith [H.data.hl] : 1 ≤ ℓ)).trans (W.high x hx)
  have he := NearBU50.weighted H.data.hℓ.le hk (hb k hk ht) hp
    (fun x => (mark_bounds f x).1) (fun x => (mark_bounds f x).2)
    (fun x => (W.cap x).trans hu) hs
  have hm : mass (mark f) = ∑ x, mark f x :=
    sum_congr rfl (fun _ _ => abs_of_nonneg (mark_bounds _ _).1)
  rw [hm,mark_size,show (∑ x, mark f x*f x^2) = energy f from mark_total f] at he
  simp only [mark_entry] at he
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ℓ^6)).trans
    (margin H.data.hn H.data.hd (Nat.cast_nonneg _) H.data.min (density W) hr hh W.norm)

end MeanBW50
#print axioms MeanBW50.small
