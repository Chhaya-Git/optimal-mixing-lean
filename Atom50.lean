module
public import AtomBudget50

@[expose] public section

/-! Uniform redraw at a child after a collection of its neighbours
have drawn independently from their long lists. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Coupon Frame45 Independent44 Rare44
open AtomBudget50 Root44
open Draw44 (expect)
namespace Atom50
set_option maxHeartbeats 2300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {A : Finset V} {v y : V} {ℓ K R : ℝ}

omit [Fintype C] in
lemma eff0 (s : LState G L) (y : V) : eff L 0 s y = act L s y := by
  simp [eff,skip]

lemma list_cap (s : LState G L) (y : V) (i : C) :
    (Branch50.draw s y).p i ≤ 1 / ((act L s y).card:ℝ) :=
  (Draw44.unif_atom _ _ _).trans_eq (by rw [eff0])

lemma short_root (H : Frame G L ℓ K) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (hi : Indep G A) (hy : A ⊆ G.nb y) (s : LState G L)
    (hk : ((G.nb y \ A).card:ℝ) ≤ 1 + exp ℓ / ℓ^3)
    (ha : ∀ v ∈ A, 1 / ((act L s v).card:ℝ) ≤ R/ℓ) :
    (experiment L A 0).hit (fun t => ((act L t y).card:ℝ) ≤ level R ℓ) s ≤ 1/level R ℓ := by
  let q := (Fintype.card C:ℝ)
  let r := Frame45.ratio (Fintype.card C) ℓ
  let b := ((rootSet L 0 A s y).card:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr H.hq
  have hr : q*r = exp ℓ := by change q * (exp ℓ / q) = _; field_simp
  have W := H.window 0
  have hp := Slack44.q_exp_ge W.hB W.hlarge rfl W.hr W.hr0 W.hthr W.hrℓ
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
    hR hq W.hr0 W.hrℓ hp hh
  rw [Marked44.hit_act_run L 0 hi hy]
  refine AtomBudget50.tail _ _ (r+4*R) _ (level_pos h0 R) ?_ ?_ hsize
  · intro p hp i
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact (list_cap s v i).trans ((ha v (mem_toList.mp hv)).trans (AtomBudget50.ratio H.min hc))
  have hh' : (A.card:ℝ) ≤ exp ℓ := (Nat.cast_le.mpr (card_le_card hy)).trans (H.deg y)
  have hsum : collision (Marked44.qs L 0 A s) ≤ q*R := by
    rw [Marked44.qs,Draw44.collision_unif,← List.sum_toFinset _ A.nodup_toList,A.toList_toFinset]
    refine (sum_le_sum fun v hv => (show 1 / ((eff L 0 s v).card:ℝ) ≤ R/ℓ from
      by rw [eff0]; exact ha v hv)).trans ?_
    rw [sum_const,nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ h0]
    linarith only [mul_le_mul_of_nonneg_right (hh'.trans hd) (by linarith : 0 ≤ R)]
  rw [show (Marked44.qs L 0 A s).length = A.card from (List.length_map _).trans A.length_toList]
  exact (add_le_add (hh'.trans_eq hr.symm) (mul_le_mul_of_nonneg_left hsum
    (by norm_num : (0:ℝ) ≤ 2))).trans hcost

theorem atom (H : Frame G L ℓ K) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (hi : Indep G A) (hy : A ⊆ G.nb y) (s : LState G L)
    (hk : ((G.nb y \ A).card:ℝ) ≤ 1 + exp ℓ / ℓ^3)
    (ha : ∀ v ∈ A, 1 / ((act L s v).card:ℝ) ≤ R/ℓ) (i : C) :
    expect (experiment L A 0) (fun t => (Branch50.draw t y).p i) s ≤ cap R/ℓ := by
  let X := experiment (G:=G) L A 0
  let J (t : LState G L) := ((act L t y).card:ℝ) ≤ level R ℓ
  have he (t : LState G L) : (Branch50.draw t y).p i ≤ ind (J t) + 1/level R ℓ := by
    by_cases h : J t
    · rw [ind_pos h]
      exact ((Branch50.draw t y).le i).trans
        (le_add_of_nonneg_right (one_div_pos.mpr (level_pos H.pos R)).le)
    rw [ind_neg h,zero_add]
    exact (list_cap t y i).trans (one_div_le_one_div_of_le (level_pos H.pos R) (le_of_not_ge h))
  refine (Copy50.mono X he s).trans ?_
  simp only [Draw44.expect,mul_add,sum_add_distrib,← sum_mul,X.stochastic,one_mul]
  have h : X.hit J s ≤ 1/level R ℓ := short_root H hR hc hi hy s hk ha
  exact (add_le_add h le_rfl).trans_eq (by unfold level cap; field_simp; ring)

end Atom50
#print axioms Atom50.short_root
#print axioms Atom50.atom
