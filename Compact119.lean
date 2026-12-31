module
public import Period118
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! Compactness separates both modulus-one points uniformly from all
phases at a prescribed positive distance from either point. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1800000
variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C} {μ : marked118 C d → ℝ}

theorem series_cont119 (N : C → Finset C) (μ : marked118 C d → ℝ) :
    ContinuousOn (series118 N μ) {t : reps118 N → ℂ | ∀ e, ‖t e‖ = 1} := by
  unfold series118
  refine continuousOn_finsetSum _ fun p _ => continuousOn_const.mul
    (continuousOn_finsetProd _ fun e _ => ?_)
  refine (continuous_apply e).continuousOn.zpow₀ _ fun t ht => Or.inl ?_
  exact norm_ne_zero_iff.mp ((ht e).trans_ne one_ne_zero)

theorem away119 (h : peaks118 N μ) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ t : reps118 N → ℂ, (∀ e, ‖t e‖ = 1) →
      ε ≤ ‖t - 1‖ → ε ≤ ‖t + 1‖ → ‖series118 N μ t‖ ≤ ρ := by
  let T := {t : reps118 N → ℂ | ∀ e, ‖t e‖ = 1}
  let S := T ∩ {t | ε ≤ ‖t - 1‖ ∧ ε ≤ ‖t + 1‖}
  have hT : IsCompact T := by
    have hc := isCompact_pi_infinite (X:=fun _ : reps118 N => ℂ)
      (s:=fun _ => Metric.sphere (0:ℂ) 1) (fun _ => isCompact_sphere _ _)
    simpa only [T,Metric.mem_sphere,dist_zero_right] using hc
  have hS : IsCompact S := by
    apply hT.inter_right
    rw [Set.ofPred_and]
    exact (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le continuous_const (continuous_id.add continuous_const).norm)
  by_cases hs : S.Nonempty
  · obtain ⟨t,ht,hmax⟩ := hS.exists_isMaxOn hs
      ((series_cont119 N μ).norm.mono Set.inter_subset_left)
    obtain ⟨ht₀,ht₁,ht₂⟩ := ht
    obtain ⟨hpeak,hle,_⟩ := h t ht₀
    refine ⟨‖series118 N μ t‖,norm_nonneg _,lt_of_le_of_ne hle ?_,
      fun u hu hu₁ hu₂ => hmax (show u ∈ S from ⟨hu,hu₁,hu₂⟩)⟩
    intro heq
    rcases hpeak.mp heq with hp|hp
    · have h1 : t = 1 := funext hp
      rw [h1,sub_self,norm_zero] at ht₁
      exact he.not_ge ht₁
    have h2 : t = -1 := funext hp
    rw [h2,neg_add_cancel,norm_zero] at ht₂
    exact he.not_ge ht₂
  exact ⟨0,le_rfl,zero_lt_one,fun t ht h₁ h₂ => (hs ⟨t,ht,h₁,h₂⟩).elim⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.series_cont119
#print axioms PaperB.Overlap107.away119
