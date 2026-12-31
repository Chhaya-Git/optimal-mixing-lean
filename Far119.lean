module
public import Compact119

@[expose] public section

/-! Uniform contraction off the two sign neighbourhoods follows by writing a perturbed law as a half mixture with the reference. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {μ ν : marked118 C d → ℝ} {E : C → (Fin d → C) → Prop}
  {t : reps118 N → ℂ}

theorem series_le119 (hm : Law μ) (ht : ∀ e, ‖t e‖ = 1) :
    ‖series118 N μ t‖ ≤ 1 := by
  rw [series_eq118 _ ht]
  exact peak_le118 hm (fun p _ => phase_norm118 (directed_norm118 ht) p)

theorem series_mixture119 (hm : Law μ) (hn : Law ν) (hv : ∀ p, μ p ≤ 2*ν p)
    (ht : ∀ e, ‖t e‖ = 1) :
    2 * ‖series118 N ν t‖ ≤ ‖series118 N μ t‖ + 1 := by
  let p := fun a => 2*ν a - μ a
  have hp : Law p := by
    refine ⟨fun a => sub_nonneg.mpr (hv a),?_⟩
    simp only [p,sum_sub_distrib,←mul_sum,hm.total,hn.total]
    norm_num
  have h : (2:ℂ) * series118 N ν t = series118 N μ t + series118 N p t := by
    unfold series118
    rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold p
    push_cast
    ring
  have hu := (norm_add_le (series118 N μ t) (series118 N p t)).trans
    (add_le_add le_rfl (series_le119 hp ht))
  rw [←h,norm_mul] at hu
  simpa only [Complex.norm_ofNat] using hu

theorem far119 (hm : Law μ) (h : peaks118 N μ) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ ν : marked118 C d → ℝ,
      Law ν → (∀ p, μ p ≤ 2*ν p) →
      ∀ t : reps118 N → ℂ, (∀ e, ‖t e‖ = 1) →
        ε ≤ ‖t - 1‖ → ε ≤ ‖t + 1‖ → ‖series118 N ν t‖ ≤ ρ := by
  obtain ⟨ρ,hp,hr,ha⟩ := away119 h he
  refine ⟨(ρ+1)/2,by positivity,by linarith only [hr],?_⟩
  intro ν hn hv t ht h₁ h₂
  linarith only [series_mixture119 hm hn hv ht,ha t ht h₁ h₂]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.series_le119
#print axioms PaperB.Overlap107.series_mixture119
#print axioms PaperB.Overlap107.far119
