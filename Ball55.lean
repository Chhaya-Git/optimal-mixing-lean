module
public import Exterior55

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows55
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L M H : ℝ}

/-! Summing the bounds on the weighted square and on the local
error after subdivision by the relevant exterior respectively. -/

def Branches (V : Type*) (v h : ℝ) : Prop :=
  ∃ (D : Fibres V) (b : ℝ), D.centred ∧ b ≤ 1 ∧ v ≤ D.loss b ∧ D.birth ≤ h

omit [Fintype V] in
lemma incident_bound {v h : ℝ} (p : Branches V v h) : v ≤ 6*h := by
  obtain ⟨D,b,hc,hb,hv,hd⟩ := p
  linarith only [hv,hd,D.residual hc hb]

def Rows (Ω V : Type*) [Fintype Ω] [Fintype V] (L H y e h : ℝ) : Prop :=
  ∃ (n : ℕ) (s : Fin n → Exterior Ω V L H),
    y ≤ ∑ j, (s j).raised ∧ (∑ j, (s j).mass2) ≤ e ∧ (∑ j, (s j).form) ≤ h

lemma mass_bound {y e h : ℝ} (p : Rows Ω V L H y e h) (hl : 0 ≤ L) (hh : 0 ≤ H) :
    y ≤ 1025*e + 8*L*H*h := by
  obtain ⟨n,s,hy,he,hf⟩ := p
  have c := sum_le_sum (s:=univ) fun j _ => (s j).compare hl
  rw [sum_add_distrib,← mul_sum,← mul_sum] at c
  linarith only [hy,c,he,mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 8*L*H)]

lemma price {d t : Ω → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hl : L ≤ 1/4) {δ : ℝ} (hd : 0 ≤ δ) (hu : ∀ i, d i ≤ δ)
    (ht : ∀ i, 0 ≤ t i) :
    mean μ (fun i => d i / (1-2*L) * t i) ≤ 2*δ * mean μ t := by
  rw [← scalar]
  refine mono hμ fun i => mul_le_mul_of_nonneg_right ?_ (ht i)
  rw [div_le_iff₀ (by linarith : 0 < 1 - 2*L)]
  nlinarith only [hu i,mul_le_mul_of_nonneg_left hl hd]

#print axioms mass_bound
end Rows55
