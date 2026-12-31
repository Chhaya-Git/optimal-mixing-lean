module
public import JSUpperDeep

@[expose] public section

/-!
It now suffices to handle the narrow range
  2 log q − q^(-1/10) < d/q ≤ 2 log q.
The intermediate estimates retain the sharper sufficient condition
using (log q)^2 q^(-1/8).
-/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter EnsembleY50
set_option maxHeartbeats 2000000

variable {q d : ℕ} {ℓ r : ℝ}

theorem WideScale.small_error (H : WideScale d q ℓ r) :
    30004 * ℓ^2 * tol q ≤ (q:ℝ)^(-(1/10):ℝ) := by
  have hp := H.qp
  have hℓ : 0 < ℓ := by linarith only [H.lp]
  have hlog : log ℓ ≤ ℓ/1000 := by
    have h₁ := log_le_sub_one_of_pos (show 0 < ℓ/2000 by positivity)
    rw [log_div hℓ.ne' (by norm_num)] at h₁
    linarith only [h₁,H.big,log_le_sub_one_of_pos (show (0:ℝ) < 2000 by norm_num)]
  have hpow : ℓ^3 ≤ (q:ℝ)^(1/40:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hp]
    norm_num
    linarith only [H.loglo,hlog,hℓ]
  have hs : 30004 * ℓ^2 ≤ (q:ℝ)^(1/40:ℝ) := by
    linarith only [hpow,mul_le_mul_of_nonneg_right
      (show 30004 ≤ ℓ by linarith only [H.big]) (sq_nonneg ℓ)]
  refine (mul_le_mul_of_nonneg_right hs H.tol_bounds.1.le).trans_eq ?_
  rw [tol,←rpow_add hp]
  norm_num

theorem coreSlack_of_gap (hl : 10^36 ≤ log (d:ℝ)) (h : coreZone150 d q)
    (hg : (d:ℝ)/q + (q:ℝ)^(-(1/10):ℝ) ≤ 2*log (q:ℝ)) :
    coreSlack d q := by
  have H := coreWide hl h
  have hp := H.qp
  have hq : 1 ≤ (q:ℝ) := by linarith only [H.many]
  have he := H.small_error
  have he' := H.overlapError.2.2
  unfold coreSlack
  dsimp only
  rcases le_total ((d:ℝ)/q) (3/2*log (q:ℝ)) with hr|hr
  · have ht : (q:ℝ)^(-(1/10):ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num)
    have hm : q * exp (-((d:ℝ)/q)) ≤ 1 := by
      rw [exp_neg, ←div_eq_mul_inv,div_le_one (exp_pos _),←log_le_iff_le_exp hp]
      have hle := (one_le_div hp).mp (show 1 ≤ (d:ℝ)/q by linarith only [h.2.1,hl])
      linarith only [h.2.1,log_le_log hp hle]
    linarith only [he,he',ht,hm,hr,H.big]
  have hm : q * exp (-((d:ℝ)/q)) ≤ 1/√q := by
    rw [←log_le_log_iff (mul_pos hp (exp_pos _)) (by positivity),
      log_mul hp.ne' (exp_pos _).ne',log_exp,log_div one_ne_zero (by positivity),
      log_one,log_sqrt hp.le]
    linarith only [hr]
  have hs := H.overlapError.2.1
  rw [show (2:ℝ)/√q = 2*(1/√q) by ring] at hs
  linarith only [hg,hm,hs,he]

theorem deepMany (hl : 10^36 ≤ log (d:ℝ)) (h : coreZone150 d q)
    (hg : (d:ℝ)/q + (q:ℝ)^(-(1/10):ℝ) ≤ 2*log (q:ℝ)) {γ : ℝ} (hγ : 0 < γ) :
    likely137 d (fun n G => exp ((n:ℝ)*(Draw84.rate d q - γ)) < Y115 q G) :=
  manyFromProfile (coreCriterion hl h (coreSlack_of_gap hl h hg)) hγ

theorem smallFrozen (hl : 10^36 ≤ log (d:ℝ)) (h : smallPalette140 d q)
    (hg : (d:ℝ)/q + (q:ℝ)^(-(1/10):ℝ) ≤ 2*log (q:ℝ)) :
    likely137 d (fun n G => ∃ f : Fin n → Fin q, frozen115 G f) := by
  rcases lt_or_ge ((d:ℝ)/q) (log (d:ℝ)+10) with hr|hr
  · exact frozenUpper hl ⟨h,hr⟩
  have hc : coreZone150 d q := ⟨h.1,hr,by
    linarith only [hg,Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) q) (-(1/10):ℝ)]⟩
  exact frozenCoreSlack hl hc (coreSlack_of_gap hl hc hg)

theorem smallFrozen199 (hl : 10^36 ≤ log (d:ℝ)) (h : smallPalette140 d q)
    (hg : (d:ℝ)/q ≤ 199/100*log (q:ℝ)) :
    likely137 d (fun n G => ∃ f : Fin n → Fin q, frozen115 G f) := by
  rcases lt_or_ge ((d:ℝ)/q) (log (d:ℝ)+10) with hr|hr
  · exact frozenUpper hl ⟨h,hr⟩
  have ht : (q:ℝ)^(-(1/10):ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ q by have := h.1; omega))
      (by norm_num)
  exact smallFrozen hl h (by linarith only [ht,hr,hg,hl])

def nearColourability (d q : ℕ) : Prop :=
  coreZone150 d q ∧ 2*log (q:ℝ) < (d:ℝ)/q + (q:ℝ)^(-(1/10):ℝ) ∧
    0 ≤ allRate148 d q

def residualInput (d : ℕ) : Prop :=
  ∀ q, nearColourability d q →
    likely137 d (fun _ G => feasible140 G q → components140 G q)

theorem residualSuffices (hi : ∀ᶠ d : ℕ in atTop, residualInput d) :
    ∀ᶠ d : ℕ in atTop, likely137 d (below140 d) := by
  filter_upwards [hi,rapid_side137,eventually_gt_atTop 0,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (10^36:ℝ))] with d h ht hd hl
  change 10^36 ≤ log (d:ℝ) at hl
  have byPalette (q : ℕ) (hq : smallPalette140 d q) :
      likely137 d (fun _ G => feasible140 G q → components140 G q) := by
    rcases lt_or_ge ((d:ℝ)/q) (log (d:ℝ)+10) with hr|hr
    · exact upper150 (frozenUpper hl ⟨hq,hr⟩)
    rcases le_or_gt ((d:ℝ)/q + (q:ℝ)^(-(1/10):ℝ)) (2*log (q:ℝ)) with hg|hg
    · exact upper150 (smallFrozen hl hq hg)
    rcases lt_or_ge (allRate148 d q) 0 with hm|hm
    · exact (no148 hd hq.1 hm).mono (Eventually.of_forall fun _ _ hu hf => (hu hf).elim)
    have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hq.1; omega)
    have ht' : (d:ℝ)/q ≤ 2*log (q:ℝ) := by
      by_contra! hu
      exact hm.not_gt (impossible148 hq.1 (by linarith only [(lt_div_iff₀ hp).mp hu]))
    exact h q ⟨⟨hq.1,hr,ht'⟩,hg,hm⟩
  let S := (range (d+1)).filter (smallPalette140 d)
  apply (ht.all S (fun q _ G => feasible140 G q → components140 G q)
    (fun _ hu => byPalette _ (mem_filter.mp hu).2)).mono
  refine Eventually.of_forall fun _ _ hG q hq => hG.2 q (mem_filter.mpr ⟨?_,hq⟩)
  have hu : (q:ℝ) ≤ d := hq.2.trans (div_le_self (Nat.cast_nonneg _)
    (by linarith only [hl,log_small141 hl,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]))
  exact mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hu))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.coreSlack_of_gap
#print axioms PaperB.Overlap107.deepMany
#print axioms PaperB.Overlap107.smallFrozen
#print axioms PaperB.Overlap107.smallFrozen199
#print axioms PaperB.Overlap107.residualSuffices
