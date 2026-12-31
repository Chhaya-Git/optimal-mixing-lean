module
public import RowsG50

@[expose] public section

/-! Jensen's bound for the reciprocal test. Any nonsingleton
list is allowed provided the total collision price is small. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Coupon Frame45 Independent44 Rare44
open AtomBudget50 Root44
open Draw44 (expect)
open Atom50
namespace CouponG50
set_option maxHeartbeats 2300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {A : Finset V} {v y : V} {ℓ K R : ℝ}

lemma short_root (H : Frame G L ℓ K) (hR : 1 ≤ R)
    (hi : Indep G A) (hy : A ⊆ G.nb y) (s : LState G L)
    (hk : ((G.nb y \ A).card:ℝ) ≤ 1 + exp ℓ / ℓ^3)
    (ha : ∀ v ∈ A, 1 / ((act L s v).card:ℝ) ≤ 1/2)
    (hp : ∑ v ∈ A, MomentG50.price s v ≤ exp ℓ * R / ℓ) :
    (experiment L A 0).hit (fun t => ((act L t y).card:ℝ) ≤ level R ℓ) s ≤ exp (-(level R ℓ)) := by
  let q := (Fintype.card C:ℝ)
  let r := Frame45.ratio (Fintype.card C) ℓ
  let b := ((rootSet L 0 A s y).card:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr H.hq
  have hr : q*r = exp ℓ := by change q * (exp ℓ / q) = _; field_simp
  have W := H.window 0
  have hqexp := Slack44.q_exp_ge W.hB W.hlarge rfl W.hr W.hr0 W.hthr W.hrℓ
  have hd : exp ℓ ≤ q*ℓ := hr.symm.trans_le (mul_le_mul_of_nonneg_left W.hrℓ hq.le)
  have h0 : 0 < ℓ := H.pos
  have hh : (q-b)*ℓ ≤ q/1000 := by
    refine AtomBudget50.room H.min hd ?_
    have he := card_rootSet L 0 (A:=A) s y
    simp only [skips,skip,Nat.not_lt_zero,filter_false,card_empty,add_zero] at he
    have he' : ((L y).card:ℝ) ≤ b + ((G.nb y \ A).card:ℝ) := by unfold b; exact_mod_cast he
    have hb : ((univ \ L y).card:ℝ) + ((L y).card:ℝ) = q := by
      unfold q
      exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ (L y))).trans card_univ
    linarith only [hk,H.bans y,he',hb]
  obtain ⟨hcost,hsize⟩ := AtomBudget50.size (by linarith [H.min] : 1 ≤ ℓ)
    hR hq W.hr0 W.hrℓ hqexp hh
  rw [Marked44.hit_act_run L 0 hi hy]
  refine RareS50.exponential _ _ (r+4*R) _ (level_pos h0 R) ?_ ?_ hsize
  · intro p hp i
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact (list_cap s v i).trans (ha v (mem_toList.mp hv))
  have hh' : (A.card:ℝ) ≤ exp ℓ := (Nat.cast_le.mpr (card_le_card hy)).trans (H.deg y)
  have hsum : collision (Marked44.qs L 0 A s) ≤ q*R := by
    rw [Marked44.qs,Draw44.collision_unif,← List.sum_toFinset _ A.nodup_toList,A.toList_toFinset]
    simp only [eff0]
    refine hp.trans ?_
    rw [div_le_iff₀ h0]
    linarith only [mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ R)]
  rw [show (Marked44.qs L 0 A s).length = A.card from (List.length_map _).trans A.length_toList]
  exact (add_le_add (hh'.trans_eq hr.symm) (mul_le_mul_of_nonneg_left hsum
    (by norm_num : (0:ℝ) ≤ 2))).trans hcost

lemma power {P : ℝ} (hl : 10^36 ≤ ℓ) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (hr : cap P ≤ R) : exp (-(level P ℓ)) ≤ 1/ℓ^20 := by
  have hp : 0 < ℓ := by linarith
  have h : R ≤ log ℓ := by
    rw [Real.le_log_iff_exp_le hp]
    unfold cap at hc
    have he : exp R ≤ exp (4*R) := exp_le_exp.mpr (by linarith)
    linarith [exp_pos R]
  have h1 : 0 < log ℓ := by linarith
  have h2 := Real.pow_div_factorial_le_exp (log ℓ) h1.le 4
  rw [Real.exp_log hp] at h2
  norm_num [Nat.factorial] at h2
  have h3 : 10 * (log ℓ)^2 ≤ ℓ := by
    have ha : (10 * (log ℓ)^2)^2 ≤ ℓ^2 := by
      linarith only [h2,mul_le_mul_of_nonneg_left hl hp.le,hp]
    exact le_of_sq_le_sq ha hp.le
  rw [exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,level,
    le_div_iff₀ (by positivity)]
  norm_num
  unfold cap at hr
  linarith only [h3,mul_le_mul_of_nonneg_left (hr.trans h) h1.le]

end CouponG50
#print axioms CouponG50.short_root
#print axioms CouponG50.power
