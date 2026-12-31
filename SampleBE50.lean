module
public import ModeBE50

@[expose] public section

/-! Sample strings with fixed frequencies by conditioning independent draws. -/
noncomputable section
open scoped Classical
open Finset Real
namespace SampleBE50
set_option maxHeartbeats 1700000
variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : X → I} {f : I → ℕ} {n d m s t : ℕ}

open HistBE50 ProjectBE50 ModeBE50 DrawO50

lemma mass (X : Type*) [Fintype X] {p : I → ℝ} (hp : Law p) (f : I → ℕ) :
    (slice X f).card*likelihood p f ≤ 1 := by
  have ha := DrawO50.total hp X
  simp only [E,mul_one] at ha
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg
    (subset_univ (slice X f)) (fun _ _ _ => positive hp _)).trans_eq ha)
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_congr rfl fun g hg => ?_).le
  rw [weight,HistBE50.prod,HistBE50.mem.mp hg]
  rfl

lemma transfer (X : Type*) [Fintype X] {p : I → ℝ} (hp : Law p)
    (P : (X → I) → Prop) (f : I → ℕ) :
    ((slice X f).filter P).card*likelihood p f ≤ ∑ g with P g, weight p g := by
  have hs : (slice X f).filter P ⊆ univ.filter P := filter_subset_filter _ (subset_univ _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => positive hp _))
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_congr rfl fun g hg => ?_).le
  rw [weight,HistBE50.prod,HistBE50.mem.mp (mem_filter.mp hg).1]
  rfl

theorem upper (h : Y → I) (P : (X → I) → Prop) (a : X ≃ Y) (hn : 0 < Fintype.card X) :
    ((hits X h P).card:ℝ)/(Fintype.card X).factorial ≤
      exp (price I (Fintype.card X)) *
        ∑ g with P g, weight (empirical (freq h) (Fintype.card X)) g := by
  have he := (HistBE50.total h).trans (Fintype.card_congr a).symm
  have hv : 0 < (slice X (freq h)).card :=
    card_pos.mpr ⟨h ∘ a,HistBE50.mem.mpr (perm _ _)⟩
  rw [fraction h P a,div_le_iff₀ (by positivity)]
  have ht := mul_le_mul_of_nonneg_left (mode X he hn)
    (Nat.cast_nonneg (α:=ℝ) ((slice X (freq h)).filter P).card)
  have hu := mul_le_mul_of_nonneg_left (transfer X (law he hn) P (freq h))
    (Nat.cast_nonneg (α:=ℝ) (slice X (freq h)).card)
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hu (exp_pos (price I (Fintype.card X))).le]

theorem balanced (X I : Type*) [Fintype X] [Fintype I] (t : ℕ)
    (hn : 0 < Fintype.card X) (he : Fintype.card I*t = Fintype.card X) :
    exp (-price I (Fintype.card X))*(Fintype.card I:ℝ)^Fintype.card X ≤
      (slice X (fun _ : I => t)).card := by
  have hi : 0 < Fintype.card I := Nat.pos_of_mul_pos_right (he.symm ▸ hn)
  have ht : 0 < t := Nat.pos_of_mul_pos_left (he.symm ▸ hn)
  have h := mode (f:=fun _ : I => t) X (by simpa using he) hn
  have hp : likelihood (empirical (fun _ : I => t) (Fintype.card X)) (fun _ => t) =
      1/(Fintype.card I:ℝ)^Fintype.card X := by
    unfold likelihood empirical
    rw [prod_const,card_univ,← pow_mul,mul_comm t,he,
      show (t:ℝ)/Fintype.card X = (Fintype.card I:ℝ)⁻¹ by rw [← he,Nat.cast_mul]; field_simp,
      inv_pow,one_div]
  rwa [hp,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at h

end SampleBE50
#print axioms SampleBE50.mass
#print axioms SampleBE50.upper
#print axioms SampleBE50.balanced
