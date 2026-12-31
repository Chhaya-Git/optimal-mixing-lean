module
public import BoundBX50

@[expose] public section

/-! The centred spectral estimate in the uniform simple regular graph law. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 NetBS50 SpikesBV50 BudgetBV50 TallBU50 SlotsBF50 EnsembleY50 RangeF50
namespace SpectrumBX50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open BoundBX50

variable (H : Range n d q ℓ)
include H

lemma tail (hx : PayBP50.floor n d ≤ x) : exp (-x) ≤ (d:ℝ)^3/n := by
  have hd := H.data.hd
  have hn := H.data.hn
  rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) hn,one_mul]
  unfold PayBP50.floor at hx
  exact (div_le_iff₀' (by positivity)).mp (hx.trans (show x ≤ exp x by linarith only [add_one_le_exp x]))

lemma total :
    WeightedBP50.error n d ℓ + 2*exp (-(n:ℝ)/4) + 2/(n:ℝ) +
      exp (-(4*BudgetBV50.bound n ℓ)) ≤ 8*(d:ℝ)^3/n := by
  have hn := H.data.hn
  have hd := H.data.hd
  have hp : 4 ≤ (d:ℝ)^3 := by
    linarith only [H.data.hl,H.data.high,le_self_pow₀
      (by linarith [H.data.hl,H.data.high] : 1 ≤ (d:ℝ)) (by decide : 3≠0)]
  have hf : PayBP50.floor n d ≤ n/4 := by
    unfold PayBP50.floor
    exact div_le_div_of_nonneg_left hn.le (by norm_num) hp
  have hh := PayBP50.unit H
  have he := tail H (x:=PayBP50.floor n d*ℓ)
    (le_mul_of_one_le_right (by linarith) (by linarith [H.data.hl]))
  have ha := tail H (x:=4*BudgetBV50.bound n ℓ) (by linarith [BudgetBV50.floor H])
  have hi : 2/(n:ℝ) ≤ 2*((d:ℝ)^3/n) := by rw [← mul_div_assoc];gcongr;linarith
  rw [neg_div,WeightedBP50.error,mul_div_assoc,mul_div_assoc]
  linarith only [tail H hf,he,ha,hi]

omit H in
theorem probability (H : Range (Fintype.card V) d q ℓ) (hm : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V => ¬Centred45.residual G d) ≤
      8*(d:ℝ)^3/Fintype.card V := by
  obtain ⟨m,h⟩ := hm
  rw [← two_mul] at h
  have he := LawM50.combine d (WeightedBP50.probability H h) (NetBS50.probability H h)
    (fun _ _ => And.intro)
  have ht := LawM50.combine d he (ImbalanceBT50.probability H.data)
    (fun _ _ => And.intro)
  refine (LawM50.combine d ht (PulsesBV50.probability H h) ?_).trans (total H)
  rintro G hr ⟨⟨hb,hn⟩,hc⟩ hp
  exact BoundBX50.residual H hr ⟨hb,hn,hc,hp⟩

omit H in
theorem direct (he : exp ℓ = (d:ℝ)) (hl : 10^36 ≤ ℓ)
    (hs : (d:ℝ)^6 ≤ Fintype.card V) (hm : Even (Fintype.card V*d)) :
    uniform d (fun G : Network V => ¬Centred45.residual G d) ≤
      8*(d:ℝ)^3/Fintype.card V := by
  have hd : 1 ≤ (d:ℝ) := by linarith only [he,hl,add_one_le_exp ℓ]
  have h : ScopeH50.Data (Fintype.card V) d ℓ :=
    ⟨hl,he,(pow_le_pow_right₀ hd (by decide : 2 ≤ 6)).trans hs⟩
  refine probability (q:=d) (ℓ:=ℓ) ⟨h,hs,Nat.cast_pos.mp h.hd,by omega,?_⟩ hm
  rw [div_self h.hd.ne',RangeF50.limit]
  linarith only [(DensityM50.logarithm h).2,hl,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

end SpectrumBX50
#print axioms SpectrumBX50.direct
#print axioms SpectrumBX50.probability
