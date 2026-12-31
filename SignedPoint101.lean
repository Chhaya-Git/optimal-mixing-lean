module
public import SignedCheck101

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93.Signed101
open Finset Real Independent44 Rare44 Redraw48 Penalty87 Tables92
set_option maxHeartbeats 1800000

variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {U : Finset V} {σ : G.State C} {x : V}
    {a : ↥(Pins50.lists G U σ x)} {ℓ : ℝ} {d : ℕ}

theorem point {q : ℕ} {σ' : G.State (Fin q)} {a' : ↥(Pins50.lists G U σ' x)} [Nonempty V] (h : graphReady d 100 choiceB G)
    (hr : ∀ v, (G.nb v).card = d) (hd : 1 < d)
    (hL : 10^36 ≤ log (d:ℝ)) (hl : 2 ≤ log (d:ℝ))
    (hbig : 10^10*(1+2*choiceB) ≤ log (log d))
    (hq : eligible d (log d) q) (hu : ObserveU50.Classes G (log d))
    (s : Space G U σ' x a') (Z : Finset V)
    (hz : (Z.card:ℝ) ≤ Fintype.card V/((d:ℝ)*(log d)^10))
    (hA : ∀ v ∉ Z, masks s v = univ)
    (ht : errors hl s < tolerance (Fintype.card V) d (log d)) :
    ¬bad100 G (masks s) (cutoff100 (log d)) (colour s) := by
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hp := log_pos hd'
  obtain ⟨hm,hshort,hmove⟩ := estimates hL hl hu s (by rw [exp_log (zero_lt_one.trans hd')]; exact ht)
  rw [exp_log (zero_lt_one.trans hd')] at hmove
  let c := colour s
  let A := masks s
  let F := flexible G none A c
  let D := actual G none A c
  have hzero : exterior c none = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
    nonblank s y (mem_filter.mp hy).2
  have hj : 0 < deletionLimit q := by
    have hh := hq.1
    unfold deletionLimit
    omega
  have hlo : 1-100/log (d:ℝ) ≤ 1-fractionOf (exterior c none) := by
    rw [hzero]; simp [fractionOf]; positivity
  have hhi : 1-fractionOf (exterior c none) ≤ 1-((0:ℕ):ℝ)/deletionLimit q := by
    rw [hzero]; simp [fractionOf]
  have inside : ∀ y ∈ F, c y ≠ none := flex_inside _ _ _ _
  obtain ⟨hmin,hs⟩ := h.1.1 q hq 0 hj c F Z (adm s).proper
    (flex_outside G none A c Z hA) inside hz hlo hhi
  have hband : inBand d q := ⟨hq.1,hq.2.1⟩
  have hq' := mem_Icc.mp (band_size hd (by linarith only [hbig,choice.1]) hband)
  obtain ⟨hℓ,ha,he,hb,hb'⟩ := window choice.1 hp hbig
  obtain ⟨hz',_,ho,ho'⟩ := bad_budget hn hd'.le hℓ
    (by exact_mod_cast hq'.1 : 1 ≤ (q:ℝ)) (Nat.cast_le.mpr hq'.2)
  have hmiss := (omitted_sum hr F).trans h.2.2
  have hden : (1 - fractionOf (exterior c none))*Fintype.card V = Fintype.card V := by
    rw [hzero]; simp [fractionOf]
  rw [hden] at hmin hs
  have hlower := mul_le_mul_of_nonneg_right hmin hn.le
  rw [div_mul_cancel₀ _ hn.ne'] at hlower
  have hf : fraction choiceB ≤ (F.card:ℝ)/Fintype.card V := by
    by_contra! hsmall
    have hrel : choiceB*log d*(F.card:ℝ) < releaseCount G c none F Z (log d) := by
      have hrel' := hs hsmall.le
      rwa [show choiceB*((F.card:ℝ)/Fintype.card V)*log d*Fintype.card V =
        choiceB*log d*(F.card:ℝ) by field_simp] at hrel'
    have hboost := (D.boost none Z hl _ (retained_sub _ _) h.2.1 hm le_rfl choice.2
      (hmiss.trans (ho.trans hlower)) hrel).trans_le (D.blocked_le G none A hl hA)
    have hdouble := doubled (Nat.cast_nonneg _) hboost
    have hbad : (F.card:ℝ)/3 < tolerance (Fintype.card V) d (log d) :=
      hdouble.trans_lt hmove
    exact not_lt_of_ge (div_le_div_of_nonneg_right (ho.trans hlower) (by norm_num : (0:ℝ) ≤ 3)) hbad
  rw [← hden] at hf
  have hlarge := h.1.2 q hband 0 hj c F inside hlo hhi hf
  intro hbad
  exact bad100_of (nonblank s) hbad
    (le_of_not_gt (exclude_short D G none A Z hl hA h.2.1 hm (hmiss.trans ho')
      ha he hb hb' (hz.trans hz') le_rfl hlarge hshort))

end PaperB.Redraw93.Signed101
#print axioms PaperB.Redraw93.Signed101.point
