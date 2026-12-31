module
public import FirstRate114
public import OneProduct114

@[expose] public section

/-! At equality the vertex masses are uniform. After substituting those
masses, the word entropy upper bound forces each law to be uniform on
the valid words of its source. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → ℝ} {P : Fin q → (Fin d → Fin q) → ℝ}

theorem oneCard114 (hq : 3 ≤ q) (hd : q-1 ≤ d) (a : Fin q) :
    let m := ((univ.filter (fun z : Fin d → Fin q => validOne114 a z)).card:ℝ)
    0 < m ∧ log m = d*(log (q:ℝ) + log (1-1/(q:ℝ))) + log (Draw84.p d (q-1)) := by
  have hp := Draw84.p_pos (by omega : 0 < q-1) hd
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have h₀ : 0 < (q:ℝ) := by linarith only [hq']
  have h₁ : 0 < (q:ℝ)-1 := by linarith only [hq']
  have h₂ : 0 < 1-1/(q:ℝ) := sub_pos.mpr ((div_lt_iff₀ h₀).mpr (by linarith only [hq']))
  dsimp only
  rw [card_one114 hq,log_mul (pow_pos h₁ d).ne' hp.ne',log_pow,
    ←log_mul h₀.ne' h₂.ne',mul_sub,mul_one,mul_div_cancel₀ _ h₀.ne']
  exact ⟨by positivity,rfl⟩

namespace OneProfile114
variable (D : OneProfile114 x P)
include D

theorem tight_x (he : Draw84.rate d q ≤ onePhi114 x P) (a : Fin q) :
    x a = 1/(q:ℝ) := by
  have hd := Nat.cast_pos (α:=ℝ) |>.mpr D.len
  have hp := D.room
  have hc : 0 < (d:ℝ)/(2*(1-1/(q:ℝ))) := by positivity
  by_contra hn
  have hs : 0 < ∑ i, (x i-1/(q:ℝ))^2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨a,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)⟩
  exact (not_lt_of_ge (sub_nonneg.mpr he)) (D.quadratic.trans_lt
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hs))

theorem tight_mass (he : Draw84.rate d q ≤ onePhi114 x P) :
    entropy x = log (q:ℝ) := by
  unfold entropy
  have h : ∑ a, x a * log (x a) = ∑ a, x a * log (1/(q:ℝ)) :=
    sum_congr rfl fun a _ => by rw [D.tight_x he a]
  rw [h,←sum_mul,D.centre.total,one_mul,one_div,log_inv,neg_neg]

theorem tight_sum (he : Draw84.rate d q ≤ onePhi114 x P) :
    d*(log (q:ℝ) + log (1-1/(q:ℝ))) + log (Draw84.p d (q-1)) ≤
      ∑ a, x a * entropy (P a) := by
  have hx := D.tight_mass he
  rw [onePhi114,Draw84.rate] at he
  linarith only [he,D.word_sum,hx,congrArg (fun v => (d:ℝ)*v) hx]

theorem word_card {a : Fin q} (ha : 0 < x a) :
    entropy (P a) ≤ (d:ℝ)*(log (q:ℝ) + log (1-1/(q:ℝ))) + log (Draw84.p d (q-1)) ∧
    ((d:ℝ)*(log (q:ℝ) + log (1-1/(q:ℝ))) + log (Draw84.p d (q-1)) ≤ entropy (P a) →
      P a = oneWord114 d a) := by
  let m := ((univ.filter (fun z : Fin d → Fin q => validOne114 a z)).card:ℝ)
  have hc := oneCard114 D.large D.draws a
  have hw := one_word_law114 D.large D.draws a
  have hs (z) (hz : 0 < P a z) : 0 < oneWord114 d a z := by
    rw [oneWord114,ite_eq_left (D.support a ha z hz)]
    exact one_div_pos.mpr hc.1
  have hl (z) : P a z * log (oneWord114 d a z) = P a z * (-log m) := by
    rcases ((D.law a ha).nn z).eq_or_lt with h|h
    · rw [←h,zero_mul,zero_mul]
    rw [oneWord114,ite_eq_left (D.support a ha z h),one_div,log_inv]
  have hh : ∑ z, P a z * log (oneWord114 d a z) = -log m := by
    simp_rw [hl]
    rw [←sum_mul,(D.law a ha).total,one_mul]
  have hg := gibbs (D.law a ha) hw.nn hs
  rw [hh,hw.total,log_one] at hg
  have hc' : log m = _ := hc.2
  refine ⟨by linarith only [hg,hc'],fun h => gibbs_equality108 (D.law a ha) hw hs ?_⟩
  linarith only [hh,hg,hc',h]

theorem tight_P (he : Draw84.rate d q ≤ onePhi114 x P) :
    P = oneWord114 d := by
  have hp (a : Fin q) : 0 < x a := by rw [D.tight_x he]; exact one_div_pos.mpr D.qp
  let L := (d:ℝ)*(log (q:ℝ) + log (1-1/(q:ℝ))) + log (Draw84.p d (q-1))
  funext a
  apply (D.word_card (hp a)).2
  by_contra! hn
  have h : (∑ b, x b * entropy (P b)) < ∑ b, x b * L :=
    sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (D.word_card (hp b)).1 (hp b).le)
      ⟨a,mem_univ _,mul_lt_mul_of_pos_left hn (hp a)⟩
  rw [←sum_mul,D.centre.total,one_mul] at h
  exact (not_lt_of_ge (D.tight_sum he)) h

theorem rate114 : onePhi114 x P ≤ Draw84.rate d q ∧
    (onePhi114 x P = Draw84.rate d q → (∀ a, x a = 1/(q:ℝ)) ∧ P = oneWord114 d) :=
  ⟨D.upper,fun h => ⟨D.tight_x h.ge,D.tight_P h.ge⟩⟩

end OneProfile114
end PaperB.Overlap107
#print axioms PaperB.Overlap107.oneCard114
#print axioms PaperB.Overlap107.OneProfile114.tight_x
#print axioms PaperB.Overlap107.OneProfile114.tight_P
#print axioms PaperB.Overlap107.OneProfile114.rate114
