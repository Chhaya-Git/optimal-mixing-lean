module
public import JSUpperMoment

@[expose] public section
noncomputable section
-- Instances120
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {q d : ℕ} {ℓ r : ℝ}

theorem WideScale.one_model120 (H : WideScale d q ℓ r) :
    Model120 oneN117 (jump116 (theta116 d (q-1))) ((q:ℝ)-1)
      (mOne117 q) (oneμ118 d q) := by
  obtain ⟨hq,hd,hd',hm,_⟩ := H.params117
  have hdq : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have E := one_exp118 hq hd
  refine ⟨one_sym117,fun i h => (one_mem117 i i).mp h rfl,
    one_degree117 hq,hd',hD,hm,?_,E.law,?_,?_,?_,H.witness_one117,one_upper119 hq hdq⟩
  · rw [Fintype.card_fin]
    rfl
  · exact fun a z h i => (one_mem117 a _).mpr ((E.legal a z h).1 i)
  · intro u hu
    exact score_zero117 (q:ℝ) (mOne117 q) (one_marginal117 hq hd) hu
  · intro u
    exact score_second117 (M:=mOne117 q) H.qp hD rfl (one_second117 hq hd u)

theorem WideScale.two_model120 (H : WideScale d q ℓ r) :
    Model120 twoN117 (pairJump117 (theta116 d (q-1))) (((q:ℝ)-1)^2)
      (mTwo117 q) (twoμ118 d q) := by
  obtain ⟨hq,hd,hd',_,hm⟩ := H.params117
  have hdq : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have hD : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have E := two_exp118 hq hd
  refine ⟨two_sym117,fun i h => ((two_mem117 i i).mp h).1 rfl,
    two_degree117 hq,hd',pow_pos hD _,hm,?_,E.law,?_,?_,?_,
    H.witness_two117,two_upper119 hq hdq⟩
  · simp [Cell,mTwo117,sq]
  · exact fun a z h i => (two_mem117 a _).mpr ((E.legal a z h).1 i)
  · intro u hu
    exact score_zero117 ((q:ℝ)^2) (mTwo117 q) (pair_one117 hq hd) hu
  · intro u
    exact score_second117 (M:=mTwo117 q) (pow_pos H.qp 2) (pow_pos hD 2) rfl
      (pair_second117 hq hd u)

end PaperB.Overlap107

-- Main120
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

theorem WideScale.both_shells120 {q : ℕ} {ℓ r : ℝ} (H : WideScale d q ℓ r) :
    shellBound120 oneN117 (mOne117 q) (oneμ118 d q) ∧
    shellBound120 twoN117 (mTwo117 q) (twoμ118 d q) :=
  ⟨H.one_model120.shell,H.two_model120.shell⟩

end PaperB.Overlap107

-- Truncate121
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {N : C → Finset C} {F u x : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

theorem WideScale.both_truncations121 {q : ℕ} {ℓ r : ℝ} (H : WideScale d q ℓ r) :
    truncation121 oneN117 (mOne117 q) (oneμ118 d q) ∧
    truncation121 twoN117 (mTwo117 q) (twoμ118 d q) :=
  ⟨H.one_model120.truncate,H.two_model120.truncate⟩

end PaperB.Overlap107

-- Main121
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {d q : ℕ}

theorem moment_upper121_wide (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      let n := Fintype.card V
      exp (-(n:ℝ)*Draw84.rate d q) * moment118 e q ε 1 ≤ K ∧
      exp (-(n:ℝ)*(2*Draw84.rate d q)) * moment118 e q ε 2 ≤ K := by
  have H := wide_of_upper hq hl hb
  obtain ⟨δ,hδ,hm⟩ := moments118_wide hq hl hb hs
  obtain ⟨A,hA,n₁,h₁⟩ := H.one_model120.bounded
  obtain ⟨B,hB,n₂,h₂⟩ := H.two_model120.bounded
  refine ⟨δ,A+B+1,hδ,by positivity,?_⟩
  intro ε he hεδ
  obtain ⟨n₀,hn⟩ := hm ε he hεδ 0 1 one_pos
  refine ⟨max n₀ (max n₁ n₂),?_⟩
  intro V J _ _ _ e hV
  obtain ⟨hV₀,hV'⟩ := max_le_iff.mp hV
  obtain ⟨hV₁,hV₂⟩ := max_le_iff.mp hV'
  have hx := hn V J e hV₀
  simp only [pow_zero,one_mul] at hx
  dsimp only
  constructor
  · linarith only [(abs_lt.mp hx.1).2,h₁ V J e hV₁,hB]
  linarith only [(abs_lt.mp hx.2).2,h₂ V J e hV₂,hA]

end PaperB.Overlap107

-- Main122
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

variable {d q : ℕ} {ℓ r : ℝ}

theorem WideScale.returns122 (H : WideScale d q ℓ r) :
    (lower122 oneN117 (oneμ118 d q) ∧ upper119 oneN117 (oneμ118 d q)) ∧
    (lower122 twoN117 (twoμ118 d q) ∧ upper119 twoN117 (twoμ118 d q)) := by
  have hq := H.params117.1
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  exact ⟨⟨H.one_model120.lower (one_peaks118 hq hd) (one_damped119 hq hd),
        H.one_model120.upper⟩,
    ⟨H.two_model120.lower (two_peaks118 hq hd) (two_damped119 hq hd),
        H.two_model120.upper⟩⟩

end PaperB.Overlap107

-- Main123
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

theorem WideScale.locals123 {d q : ℕ} {ℓ r : ℝ} (H : WideScale d q ℓ r) :
    (localLower122 oneN117 (mOne117 q) (oneμ118 d q) ∧
      bounded121 oneN117 (mOne117 q) (oneμ118 d q)) ∧
    (localLower122 twoN117 (mTwo117 q) (twoμ118 d q) ∧
      bounded121 twoN117 (mTwo117 q) (twoμ118 d q)) :=
  ⟨⟨H.one_model120.local_lower H.returns122.1.1,H.one_model120.bounded⟩,
   ⟨H.two_model120.local_lower H.returns122.2.1,H.two_model120.bounded⟩⟩

end PaperB.Overlap107

-- TraceDecay116
open scoped Classical

namespace PaperB.Overlap107

open Finset Real

set_option maxHeartbeats 1600000

variable {d q : ℕ} {θ ℓ r : ℝ} {i j k l : Fin q}

theorem WideScale.transitions116 (H : WideScale d q ℓ r) :
    0 < base116 q (theta116 d (q-1)) ∧
    0 < base116 q (theta116 d (q-1))+theta116 d (q-1) ∧
    |base116 q (theta116 d (q-1))| ≤ 4/q := by
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have hp : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have ht := theta_neg116 (by omega : 2 ≤ q-1) (by omega : q-1 ≤ d)
  have hh := H.theta116_small.1.trans H.theta116_small.2
  have hs : (q:ℝ)*|theta116 d (q-1)| ≤ 3/100 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (abs_nonneg _)).trans hh
  rw [abs_of_neg ht] at hs
  have ha : 0 < base116 q (theta116 d (q-1)) :=
    div_pos (by linarith only [ht]) hp
  refine ⟨ha,?_,?_⟩
  · unfold base116
    rw [←neg_lt_iff_pos_add,lt_div_iff₀ hp]
    linarith only [ht,hs]
  rw [abs_of_pos ha,base116,div_le_div_iff₀ hp H.qp]
  linarith only [hs,H.many]

end PaperB.Overlap107

-- Geometric116
open scoped Classical

namespace PaperB.Overlap107

open Finset Real

set_option maxHeartbeats 1600000

variable {d q : ℕ} {θ ℓ r : ℝ} {i j k l : Fin q}

namespace WideScale

variable (H : WideScale d q ℓ r)

include H

theorem geometric116 :
    ∃ b C : ℝ, 0 < b ∧ (d:ℝ)*b^2 = 1/4 ∧
      ∀ n : ℕ, 1 ≤ n → |delta116 q (theta116 d (q-1)) n| ≤ C*b^n := by
  have hq : 2 ≤ q := by exact_mod_cast (show (2:ℝ) ≤ q by linarith only [H.many])
  have hd : 1 ≤ (d:ℝ) := by linarith only [H.dp,H.many]
  have hp : 0 < (d:ℝ) := by linarith only [hd]
  have hx := H.qp
  let b := √(1/(4*(d:ℝ)))
  have hb : 0 < b := by unfold b; positivity
  have he : (d:ℝ)*b^2 = 1/4 := by
    unfold b
    rw [sq_sqrt (by positivity)]
    field_simp
  have hb' : b ≤ 1 := by
    nlinarith only [le_mul_of_one_le_left (sq_nonneg b) hd,he]
  have ht : |theta116 d (q-1)| ≤ b^2/2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [H.theta116_small.1,H.theta116_small.2,he]
  have hsmall : (d:ℝ)*(4/(q:ℝ))^2 ≤ 1/16 := by
    have hr : r ≤ ℓ^2 := H.high.trans (by nlinarith only [H.lp])
    rw [H.eqn,show r*q*(4/(q:ℝ))^2 = 16*r/q by field_simp; ring]
    have h1 : 16*r/q ≤ 16*ℓ^2/q := div_le_div_of_nonneg_right
      (by linarith only [hr]) hx.le
    rw [show 16*ℓ^2/q = (4/9)*(36*ℓ^2/q) by ring] at h1
    linarith only [h1,H.theta116_small.2]
  have ha : |base116 q (theta116 d (q-1))| ≤ b/2 := by
    refine H.transitions116.2.2.trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ hp
    linarith only [hsmall,he]
  exact ⟨b,_,hb,he,trace_decay116 hq hb hb' ha ht⟩

theorem cycle_summable116 :
    Summable (fun n : ℕ => cycleMean116 d n * delta116 q (theta116 d (q-1)) n ^ 2) := by
  have hd : 1 ≤ d := by exact_mod_cast (show (1:ℝ) ≤ d by linarith only [H.dp,H.many])
  obtain ⟨b,C,hb,he,h⟩ := H.geometric116
  exact summable116 hd hb (by linarith only [he]) h

theorem walk_pos116 (n : ℕ) (hn : 2 ≤ n) :
    0 < 1 + delta116 q (theta116 d (q-1)) n := by
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  exact trace_pos116 hq H.transitions116.1 H.transitions116.2.1 hn

end WideScale

end PaperB.Overlap107

-- Eigen116
namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1300000

variable {d q : ℕ} {ℓ r : ℝ} {z : ℂ} {f : Fin q → Fin q → ℂ}

theorem WideScale.eigen116 (H : WideScale d q ℓ r)
    (hz : (∑ i, row116 f i) = 0)
    (hf : ∃ i j, i ≠ j ∧ f i j ≠ 0)
    (he : ∀ i j, i ≠ j → step116 (theta116 d (q-1)) f i j = z*f i j) :
    (d:ℝ)*(|theta116 d (q-1)|+‖z‖^2) ≤ 124*ℓ^2/q ∧ 124*ℓ^2/q < 1/8 := by
  have hq : 2 ≤ q := by exact_mod_cast (show (2:ℝ) ≤ q by linarith only [H.many])
  have hd : 1 ≤ (d:ℝ) := by linarith only [H.dp,H.many]
  have ht : |theta116 d (q-1)| ≤ 1 :=
    (le_mul_of_one_le_left (abs_nonneg _) hd).trans
      ((H.theta116_small.1.trans H.theta116_small.2).trans (by norm_num))
  exact H.square116 (eigen_norm116 hq ht hz hf he)

end PaperB.Overlap107

-- EigenOperator116
namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1800000

variable {d q : ℕ} {ℓ r θ : ℝ} {z : ℂ}

theorem WideScale.spectrum116 (H : WideScale d q ℓ r) {hq : 2 ≤ q}
    (hs : z ∈ spectrum ℂ (op116 hq (theta116 d (q-1)))) :
    (d:ℝ)*(|theta116 d (q-1)|+‖z‖^2) ≤ 124*ℓ^2/q ∧ 124*ℓ^2/q < 1/8 := by
  obtain ⟨f,hz,hf,he⟩ := spectrum_vector116 hs
  exact H.eigen116 hz hf he

end PaperB.Overlap107

-- EigenRadius116
namespace PaperB.Overlap107

open Real Finset

open scoped ENNReal NNReal

set_option maxHeartbeats 1800000

variable {d q : ℕ} {ℓ r : ℝ}

theorem WideScale.spectral_radius116 (H : WideScale d q ℓ r) (hq : 2 ≤ q) :
    let ρ := spectralRadius ℂ (op116 hq (theta116 d (q-1)))
    ρ ≠ ⊤ ∧ (d:ℝ)*(|theta116 d (q-1)| + ρ.toReal^2) ≤ 124*ℓ^2/q ∧
      124*ℓ^2/q < 1/8 := by
  let B := 124*ℓ^2/(q:ℝ)/(d:ℝ) - |theta116 d (q-1)|
  let ρ := spectralRadius ℂ (op116 hq (theta116 d (q-1)))
  have hd : 0 < (d:ℝ) := by linarith only [H.dp,H.qp]
  have hb : 0 ≤ B := by
    unfold B
    rw [sub_nonneg,le_div_iff₀ hd,mul_comm]
    exact H.theta116_small.1.trans (div_le_div_of_nonneg_right
      (by linarith only [sq_nonneg ℓ]) H.qp.le)
  have hr : ρ ≤ ENNReal.ofReal (√B) := by
    unfold ρ
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz => ?_
    have hs : ‖z‖^2 ≤ B := by
      unfold B
      rw [le_sub_iff_add_le,le_div_iff₀ hd]
      linarith only [(H.spectrum116 hz).1]
    have ht : ‖z‖ ≤ √B := Real.le_sqrt (norm_nonneg z) hb |>.mpr hs
    rw [←ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ht
  have hr' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hr'
  have hs : ρ.toReal^2 ≤ B :=
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hr' 2).trans_eq (Real.sq_sqrt hb)
  have he := (H.square116 (u:=0) (by simp)).2
  refine ⟨ne_of_lt (hr.trans_lt ENNReal.ofReal_lt_top),?_,he⟩
  unfold B at hs
  rw [le_sub_iff_add_le,le_div_iff₀ hd] at hs
  change (d:ℝ)*(|theta116 d (q-1)| + ρ.toReal^2) ≤ _
  linarith only [hs]

end PaperB.Overlap107

-- Floor125
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1600000

theorem first_floor125_wide {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ a : ℝ, 0 < δ ∧ 0 < a ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∃ n₀ : ℕ,
      ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J]
        (e : J × Bool ≃ V × Fin d), n₀ ≤ Fintype.card V →
      a ≤ exp (-((Fintype.card V:ℝ)*Draw84.rate d q)) * moment118 e q ε 1 := by
  have H := wide_of_upper hq hl hb
  obtain ⟨a,ha,n₁,h₁⟩ := H.locals123.1.1
  obtain ⟨δ,hδ,hfirst⟩ := moments118_wide hq hl hb hs
  refine ⟨δ,a/2,hδ,half_pos ha,?_⟩
  intro ε he hε
  obtain ⟨n₂,h₂⟩ := hfirst ε he hε 0 (a/2) (half_pos ha)
  refine ⟨max n₁ n₂,?_⟩
  intro V J _ _ _ e hV
  obtain ⟨hV₁,hV₂⟩ := max_le_iff.mp hV
  have hnear := (h₂ V J e hV₂).1
  simp only [pow_zero,one_mul,neg_mul] at hnear
  linarith only [(abs_lt.mp hnear).1,h₁ V J e hV₁]

end PaperB.Overlap107

-- Reciprocal125
namespace PaperB.Overlap107

open Real Filter

set_option maxHeartbeats 1400000

variable {d q : ℕ} {ℓ r : ℝ}

theorem WideScale.square125 (H : WideScale d q ℓ r) :
    Summable (fun i : ℕ => cycleMean116 d (i+1)*(delta116 q (theta116 d (q-1)) (i+1))^2) :=
  (summable_nat_add_iff
    (f:=fun n => cycleMean116 d n * delta116 q (theta116 d (q-1)) n ^ 2) 1).mpr
    H.cycle_summable116

theorem WideScale.inverse125 (H : WideScale d q ℓ r) :
    Summable (fun i : ℕ => invCost125 (cycleMean116 d (i+1))
      (delta116 q (theta116 d (q-1)) (i+1))) := by
  have hd : 1 ≤ d := by exact_mod_cast (show (1:ℝ) ≤ d by linarith only [H.dp,H.many])
  obtain ⟨b,C,hb,he,h⟩ := H.geometric116
  have ht := delta_small116 hd hb (by linarith only [he]) h
  refine (summable_nat_add_iff (f:=fun n => invCost125 (cycleMean116 d n)
    (delta116 q (theta116 d (q-1)) n)) 1).mpr ?_
  refine Summable.of_norm_bounded_eventually (H.cycle_summable116.mul_left 2) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht] with n hn
  exact inv_bound125 (cycleMean_nn116 hd n) hn

end PaperB.Overlap107

-- Scale125
namespace PaperB.Overlap107

open Real Filter

variable {ι : Type} {l : Filter ι} {W : ι → Type} [∀ n, Fintype (W n)]
    {P X : ∀ n, W n → ℝ} {G : ∀ n, W n → Prop}
    {Y : ∀ n, W n → ℕ → ℕ} {d q : ℕ} {ℓ r : ℝ}

theorem WideScale.condition125 (H : WideScale d q ℓ r) (hp : ∀ᶠ n in l, Law (P n))
    (hg : ∀ᶠ n in l, ∀ w, G n w → Y n w 0 = 0)
    (hB : Tendsto (fun n => sq125 (P n) (X n)) l (nhds (full125 (means125 d) (biases125 d q))))
    (hP : ordinary125 l P Y (means125 d))
    (hQ : weighted125 l P X Y (means125 d) (biases125 d q))
    {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in l, bad125 (P n) (X n) (G n) b < ε := by
  let K := PaperB.Overlap107.inverse125 (means125 d) (biases125 d q)
  have hK : 0 < K := exp_pos _
  have hq : 1 ≤ q := by exact_mod_cast (show (1:ℝ) ≤ q by linarith only [H.many])
  have hpos (i : ℕ) (hi : i ≠ 0) : 0 < 1 + biases125 d q i :=
    H.walk_pos116 (i+1) (by omega)
  have hb : 0 < ε/(4*K) := by positivity
  refine ⟨ε/(4*K),hb,PaperB.Overlap107.condition125 hp ?_ H.square125 H.inverse125
    ?_ hB hP hQ hb ?_⟩
  · intro i
    by_cases hi : i = 0
    · subst i
      exact Or.inl (trace_loop116 hq _)
    exact Or.inr (hpos i hi)
  · filter_upwards [hg] with n hn
    intro w hw i
    by_cases hi : i = 0
    · subst i
      exact Or.inl (hn w hw)
    exact Or.inr (hpos i hi)
  change 2*(ε/(4*K))*K < ε
  rw [show 2*(ε/(4*K))*K = ε/2 by field_simp; norm_num]
  exact half_lt_self he

end PaperB.Overlap107

-- Small125
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

theorem small_count125_wide {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → data125 d q ε →
      ∀ η : ℝ, 0 < η → ∃ z : ℝ, 0 < z ∧ ∀ᶠ n in evenSizes115 d,
        EnsembleY50.uniform d (fun G : Network (Fin n) =>
          exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G ≤ z) < η := by
  have H := wide_of_upper hq hl hb
  obtain ⟨δ,a,hδ,ha,hf⟩ := first_floor125_wide hq hl hb hs
  refine ⟨δ,hδ,?_⟩
  intro ε he hε hdata η hη
  obtain ⟨n₀,h₀⟩ := hf ε he hε
  obtain ⟨hB,Y,hg,hP,hQ⟩ := hdata
  have hp : ∀ᶠ n in evenSizes115 d, Law (pairLaw125 d n) :=
    Eventually.of_forall fun n => uniform_law125 _
  obtain ⟨b,hb',hu⟩ := H.condition125 hp hg hB hP hQ
    (mul_pos (exp_pos (-4*(d:ℝ)^2)) hη)
  refine ⟨a*b,mul_pos ha hb',?_⟩
  filter_upwards [even_eventually125 d,evenSizes115.room d,hu,
    (eventually_ge_atTop n₀).filter_mono (evenSizes115.le d)] with n h hn ht hN
  have hi : 0 < n := by have := hn.1; omega
  have : Nonempty (Fin n) := ⟨⟨0,hi⟩⟩
  have hf' := h₀ (Fin n) (Fin (n*d/2)) (deal125 h) (by simpa only [Fintype.card_fin] using hN)
  rw [Fintype.card_fin] at hf'
  apply lt_of_mul_lt_mul_left _ (exp_pos (-4*(d:ℝ)^2)).le
  exact (lower_bridge125 H.params117.2.2.1 h hn.1 ha hb' hf').trans_lt ht

end PaperB.Overlap107

-- Ratio130
open scoped Classical

namespace PaperB.Overlap107

open Real Filter

set_option maxHeartbeats 1500000

theorem ratio_bound130_wide {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ᶠ n in evenSizes115 d,
      sq125 (pairLaw125 d n) (normalized125 d q ε n) ≤ C := by
  obtain ⟨δ₁,a,hδ₁,ha,h₁⟩ := first_floor125_wide hq hl hb hs
  obtain ⟨δ₂,K,hδ₂,hK,h₂⟩ := moment_upper121_wide hq hl hb hs
  refine ⟨min δ₁ δ₂,K/a^2,lt_min hδ₁ hδ₂,?_⟩
  intro ε he hε
  obtain ⟨n₁,hlow⟩ := h₁ ε he (le_min_iff.mp hε).1
  obtain ⟨n₂,hhigh⟩ := h₂ ε he (le_min_iff.mp hε).2
  filter_upwards [even_eventually125 d,
    (eventually_ge_atTop (max 1 (max n₁ n₂))).filter_mono (evenSizes115.le d)] with n hn hn'
  obtain ⟨hpos,hbnd⟩ := max_le_iff.mp hn'
  have : Nonempty (Fin n) := ⟨⟨0,hpos⟩⟩
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hbnd
  have hlo := hlow (Fin n) _ (deal125 hn) (by simpa using hn₁)
  have hup := (hhigh (Fin n) _ (deal125 hn) (by simpa using hn₂)).2
  let z := exp (-((Fintype.card (Fin n):ℝ)*Draw84.rate d q))
  have hz : 0 < z := exp_pos _
  have hz' : z^2 = exp (-(Fintype.card (Fin n):ℝ)*(2*Draw84.rate d q)) := by
    unfold z
    rw [sq,←exp_add]
    congr 1
    ring
  rw [exact_ratio126,ratio126,dite_eq_left hn,
    ←mul_div_mul_left _ _ (pow_pos hz 2).ne',←mul_pow]
  rw [←hz'] at hup
  refine (div_le_div_of_nonneg_right hup (sq_nonneg _)).trans ?_
  exact div_le_div_of_nonneg_left hK.le (pow_pos ha 2) (pow_le_pow_left₀ ha.le hlo 2)

end PaperB.Overlap107

-- Upper130
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

variable {d q k : ℕ} {ε : ℝ}

theorem sharp130_wide {ℓ r : ℝ} (H : WideScale d q ℓ r) (hd : 0 < d)
    (hu : upper130 d q (ratio126 d q ε)) (ht : directed130 d q ε) :
    data125 d q ε := by
  have hm : planted127 d q ε :=
    reduce130 hd (normalized125 d q ε) (upper_bounded130 hu) ht
  have hp : ∀ n σ, 0 ≤ pairLaw125 d n σ := fun _ => (uniform_law125 _).nn
  have ho : ordinary125 (evenSizes115 d) (pairLaw125 d) (counts127 d) (means125 d) :=
    ordinary_of126 (Eventually.of_forall hp) (ordinary129 hd)
  have hw : weighted125 (evenSizes115 d) (pairLaw125 d) (normalized125 d q ε)
      (counts127 d) (means125 d) (biases125 d q) :=
    weighted_of126 (Eventually.of_forall hp)
      (Eventually.of_forall (normalized_nn126 d q ε)) hm
  refine data_of129 hd (tendsto_order.mpr ⟨?_,hu⟩) hm
  intro b hb
  simpa only [exact_ratio126] using below130 hp H.square125 ho hw hb

end PaperB.Overlap107

-- Local130
open scoped Classical

namespace PaperB.Overlap107

open Real Filter

set_option maxHeartbeats 1800000

private theorem compare130 {a b K x y u v η : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < K) (he : 0 < η)
    (hx : b ≤ x) (hy : a ≤ y) (hv : 0 ≤ v) (hv' : v ≤ K)
    (hxy : |x-y| < η) (huv : |u-v| < η) :
    |u/x^2 - v/y^2| ≤ η*(1/b^2 + K/(b*a)*(1/b+1/a)) := by
  have hpx := hb.trans_le hx
  have hpy := ha.trans_le hy
  rw [show u/x^2 - v/y^2 = (u-v)/x^2 - v* (x-y)/(x*y)*(1/x+1/y) by
    field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_nonneg (sq_nonneg x),abs_mul,abs_div,abs_mul,
    abs_of_nonneg hv,abs_of_pos (mul_pos hpx hpy),
    abs_of_pos (show 0 < 1/x+1/y by positivity)]
  calc
    _ ≤ η/b^2 + K*η/(b*a)*(1/b+1/a) := by gcongr
    _ = _ := by ring

theorem local_ratio130_wide {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      Tendsto (fun n => ratio126 d q ε n - local130 d q n) (evenSizes115 d) (nhds 0) := by
  have H := wide_of_upper hq hl hb
  obtain ⟨a,ha,n₁,h₁⟩ := H.locals123.1.1
  obtain ⟨a',ha',n₂,h₂⟩ := H.locals123.2.1
  obtain ⟨K,hK,n₃,h₃⟩ := H.locals123.2.2
  obtain ⟨δ₁,b,hδ₁,hb',hf⟩ := first_floor125_wide hq hl hb hs
  obtain ⟨δ₂,hδ₂,hm⟩ := moments118_wide hq hl hb hs
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro ε he hε
  obtain ⟨n₄,h₄⟩ := hf ε he (le_min_iff.mp hε).1
  refine Metric.tendsto_nhds.mpr ?_
  intro γ hγ
  let L := 1/b^2 + K/(b*a)*(1/b+1/a)
  have hL : 0 < L := by unfold L; positivity
  let η := γ/2/L
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨n₅,h₅⟩ := hm ε he (le_min_iff.mp hε).2 0 η hη
  filter_upwards [even_eventually125 d,
    (eventually_ge_atTop (1+n₁+n₂+n₃+n₄+n₅)).filter_mono (evenSizes115.le d)] with n hn hn'
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hl₁ := h₁ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₂ := h₂ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₃ := h₃ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₄ := h₄ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  have hl₅ := h₅ (Fin n) _ (deal125 hn) (by rw [Fintype.card_fin]; omega)
  simp only [pow_zero,one_mul,neg_mul] at hl₅
  let z := exp (-((Fintype.card (Fin n):ℝ)*Draw84.rate d q))
  have hz : 0 < z := exp_pos _
  have hz' : z^2 = exp (-((Fintype.card (Fin n):ℝ)*(2*Draw84.rate d q))) := by
    unfold z
    rw [sq,←exp_add]
    congr 1
    ring
  rw [←hz'] at hl₅
  rw [Real.dist_eq,sub_zero,ratio126,dite_eq_left hn,
    ←mul_div_mul_left _ _ (pow_pos hz 2).ne',←mul_pow]
  refine (compare130 ha hb' hK hη hl₄ hl₁ (ha'.le.trans hl₂) hl₃ hl₅.1 hl₅.2).trans_lt ?_
  change γ/2/L*L < γ
  rw [div_mul_cancel₀ _ hL.ne']
  exact half_lt_self hγ

end PaperB.Overlap107

-- Directed131
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

theorem directed131_wide {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → directed130 d q ε := by
  obtain ⟨δ,a,hδ,ha,h⟩ := first_floor125_wide hq hl hb hs
  refine ⟨δ,hδ,?_⟩
  intro ε he hε
  obtain ⟨n₀,hfloor⟩ := h ε he hε
  have hf : floor131 d q ε a := by
    filter_upwards [evenSizes115.room d,
      (eventually_ge_atTop n₀).filter_mono (evenSizes115.le d)] with n hn hN
    intro hnd
    have : Nonempty (Fin n) := ⟨⟨0,by have := hn.1; omega⟩⟩
    have hb' := hfloor (Fin n) _ (deal125 hnd) (by simpa using hN)
    simpa only [Fintype.card_fin] using hb'
  have hd : q-1 ≤ d := by have := spare114_wide hq hl hb; omega
  apply directed_iff131.mpr
  intro k r
  rw [← value_eq131 hq hd]
  exact limit131 hq hd _ ha hf

theorem planted131_wide {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → planted127 d q ε := by
  obtain ⟨δ,hδ,ht⟩ := directed131_wide hq hl hb hs
  obtain ⟨b,C,hb',hC⟩ := ratio_bound130_wide hq hl hb hs
  have hd : 0 < d := by have := spare114_wide hq hl hb; omega
  refine ⟨min δ b,lt_min hδ hb',?_⟩
  intro ε he hε
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hε
  exact reduce130 hd (normalized125 d q ε) ⟨C,hC ε he h₂⟩ (ht ε he h₁)

end PaperB.Overlap107

-- Below131
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter

theorem below131_wide {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    {b : ℝ} (hbelow : b < full125 (means125 d) (biases125 d q)) :
    ∀ᶠ n in evenSizes115 d, b < local130 d q n := by
  obtain ⟨δ₁,hδ₁,hp⟩ := planted131_wide hq hl hb hs
  obtain ⟨δ₂,hδ₂,hloc⟩ := local_ratio130_wide hq hl hb hs
  let ε := min δ₁ δ₂
  have he : 0 < ε := lt_min hδ₁ hδ₂
  have ht := hloc ε he (min_le_right _ _)
  have hpl := hp ε he (min_le_left _ _)
  have H := wide_of_upper hq hl hb
  have hp' : ∀ n σ, 0 ≤ pairLaw125 d n σ := fun _ => (uniform_law125 _).nn
  have ho : ordinary125 (evenSizes115 d) (pairLaw125 d) (counts127 d) (means125 d) :=
    ordinary_of126 (Eventually.of_forall hp') (ordinary129 H.params117.2.2.1)
  have hw : weighted125 (evenSizes115 d) (pairLaw125 d) (normalized125 d q ε)
      (counts127 d) (means125 d) (biases125 d q) :=
    weighted_of126 (Eventually.of_forall hp')
      (Eventually.of_forall (normalized_nn126 d q ε)) hpl
  obtain ⟨c,hc,hc'⟩ := exists_between hbelow
  filter_upwards [below130 hp' H.square125 ho hw hc',
    ht.eventually (gt_mem_nhds (sub_pos.mpr hc))] with n hn hn'
  rw [exact_ratio126] at hn
  change ratio126 d q ε n - local130 d q n < c-b at hn'
  linarith only [hn,hn']

end PaperB.Overlap107

-- Main131
open scoped Classical

namespace PaperB.Overlap107

open Real Finset

set_option maxHeartbeats 1900000

open Filter EnsembleY50

theorem data_of131_wide {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hu : upper130 d q (local130 d q)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ → data125 d q ε := by
  obtain ⟨δ₁,h₁,h⟩ := directed131_wide hq hl hb hs
  obtain ⟨δ₂,h₂,h'⟩ := local_ratio130_wide hq hl hb hs
  refine ⟨min δ₁ δ₂,lt_min h₁ h₂,?_⟩
  intro ε he hε
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp hε
  have H := wide_of_upper hq hl hb
  exact sharp130_wide H H.params117.2.2.1 (pass_upper130 hu (h' ε he he₂)) (h ε he he₁)

theorem small_if131_wide {d q : ℕ} (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : upperZone150 d q)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    (hu : upper130 d q (local130 d q)) :
    ∀ η : ℝ, 0 < η → ∃ z : ℝ, 0 < z ∧ ∀ᶠ n in evenSizes115 d,
      EnsembleY50.uniform d (fun G : Network (Fin n) =>
        exp (-((n:ℝ)*Draw84.rate d q)) * Y115 q G ≤ z) < η := by
  obtain ⟨δ,hδ,h⟩ := small_count125_wide hq hl hb hs
  obtain ⟨b,hb',hf⟩ := data_of131_wide hq hl hb hs hu
  have hp := lt_min hδ hb'
  exact h _ hp (min_le_left _ _) (hf _ hp (min_le_right _ _))

end PaperB.Overlap107
