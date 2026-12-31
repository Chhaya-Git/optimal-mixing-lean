module
public import JSUpperDet

@[expose] public section

/-!
The first input to the smaller-palette reduction. At each sufficiently
large fixed d, this proves exponentially many isolated colourings throughout
the interval L+1/10 ≤ d/q < log d + 10, on the uniform simple graph.
-/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter EnsembleY50
set_option maxHeartbeats 1900000
variable {q d : ℕ}

theorem manyUpper (hl : 10^36 ≤ log (d:ℝ)) (hu : upperZone150 d q)
    {γ : ℝ} (hγ : 0 < γ) :
    likely137 d (fun n G => exp ((n:ℝ)*(Draw84.rate d q - γ)) < Y115 q G) := by
  have H := upperScale hl hu
  have W := H.toWideScale
  have hq := W.params117.1
  have hd := W.params117.2.2.1
  have hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q := by
    refine (show exp (-(log (d:ℝ))^2/10) ≤ 1 from exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))).trans ?_
    linarith only [H.margin,hl]
  have hb : Tendsto (fun n => uniform d (fun G : Network (Fin n) =>
      Y115 q G ≤ exp ((n:ℝ)*(Draw84.rate d q - γ)))) (evenSizes115 d) (nhds 0) := by
    refine tendsto_order.mpr ⟨fun a ha =>
      Eventually.of_forall (fun n => ha.trans_le (uniform_nn115 d _)),?_⟩
    intro η hη
    obtain ⟨z,hz,hz'⟩ := small_if131_wide hq hl hu hs W.upper135 η hη
    have hdec : Tendsto (fun n : ℕ => exp (-((n:ℝ)*γ))) atTop (nhds 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hγ))
    filter_upwards [hz',(hdec.eventually (gt_mem_nhds hz)).filter_mono
      (evenSizes115.le d)] with n hn hx
    refine lt_of_le_of_lt (umono135 d ?_) hn
    intro G hG
    refine (mul_le_mul_of_nonneg_left hG (exp_pos (-((n:ℝ)*Draw84.rate d q))).le).trans ?_
    rw [←exp_add,show -((n:ℝ)*Draw84.rate d q) + n*(Draw84.rate d q - γ) = -(n*γ) by ring]
    exact hx.le
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hb
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [graphs_exist138 hd] with n hn
  simp only [←complement135 d _ hn,not_le]

theorem frozenUpper (hl : 10^36 ≤ log (d:ℝ)) (hu : upperZone150 d q) :
    likely137 d (fun n G => ∃ f : Fin n → Fin q, frozen115 G f) := by
  apply (manyUpper hl hu zero_lt_one).mono
  refine Eventually.of_forall fun n G hG => ?_
  have hy := (exp_pos _).trans hG
  by_contra! h
  apply hy.ne'
  rw [Y115,Nat.cast_eq_zero,card_eq_zero,eq_empty_iff_forall_notMem]
  exact fun c hc => h c (mem_filter.mp hc).2

theorem upperInput : ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, upperZone150 d q →
    likely137 d (fun n G => ∃ f : Fin n → Fin q, frozen115 G f) := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (10^36:ℝ))] with d hl
  exact fun _ hu => frozenUpper hl hu

theorem remainingUpper {c : ℝ} (hl : 10^36 ≤ log (d:ℝ)) :
    inputs150 c d ↔
      (∀ q : ℕ, coreZone150 d q → saving150 c d q) ∧
      (∀ q : ℕ, coreZone150 d q → (d:ℝ) ≤ (2*(q:ℝ)-1)*log q-2 → plentiful150 d q) :=
  ⟨fun h => h.2,fun h => ⟨fun _ => frozenUpper hl,h⟩⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.manyUpper
#print axioms PaperB.Overlap107.frozenUpper
#print axioms PaperB.Overlap107.upperInput
#print axioms PaperB.Overlap107.remainingUpper
