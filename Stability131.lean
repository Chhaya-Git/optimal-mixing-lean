module
public import Kernel131

@[expose] public section

/-! A tolerance for both sides of the compatibility-count comparison,
uniform in the nonnegative weight, including zero weight. -/
noncomputable section
namespace PaperB.Overlap107
open Filter Topology

theorem stability131 (k : ℕ) {c B η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ < c ∧ ∀ x y w : ℝ, 0 ≤ w → |y-B| ≤ 2*δ →
      (c-2*δ)^k * x ≤ y * w → y * w ≤ (c+δ)^k * x →
      |x - (B/c^k)*w| ≤ η*w := by
  let M := B/c^k
  have hm : c^k*M = B := mul_div_cancel₀ B (pow_pos hc k).ne'
  let up (δ : ℝ) := (c-2*δ)^k * (M+η) - (B+2*δ)
  let low (δ : ℝ) := (B-2*δ) - (c+δ)^k * (M-η)
  have h₁ : Continuous up := by unfold up; fun_prop
  have h₂ : Continuous low := by unfold low; fun_prop
  have hup : 0 < up 0 := by
    simp only [up,mul_zero,sub_zero,add_zero,mul_add,hm]
    exact sub_pos.mpr (lt_add_of_pos_right _ (mul_pos (pow_pos hc k) hη))
  have hlo : 0 < low 0 := by
    simp only [low,mul_zero,sub_zero,add_zero,mul_sub,hm]
    exact sub_pos.mpr (sub_lt_self _ (mul_pos (pow_pos hc k) hη))
  have ht : ∀ᶠ δ in 𝓝 (0:ℝ), 0 < up δ ∧ 0 < low δ ∧ δ < c/2 :=
    ((h₁.tendsto 0).eventually (lt_mem_nhds hup)).and
      (((h₂.tendsto 0).eventually (lt_mem_nhds hlo)).and (gt_mem_nhds (half_pos hc)))
  obtain ⟨δ,hδ,hu,hl,hd⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from
    self_mem_nhdsWithin).and (ht.filter_mono nhdsWithin_le_nhds)).exists
  have hd' : 2*δ < c := by linarith
  refine ⟨δ,hδ,hd',?_⟩
  intro x y w hw hy hx hx'
  have hb := abs_le.mp hy
  have hu' : y ≤ (c-2*δ)^k * (M+η) :=
    (show y ≤ B+2*δ by linarith only [hb.2]).trans (sub_pos.mp hu).le
  have hl' : (c+δ)^k * (M-η) ≤ y :=
    (sub_pos.mp hl).le.trans (by linarith only [hb.1])
  have hx₁ := hx.trans (mul_le_mul_of_nonneg_right hu' hw)
  have hx₂ := (mul_le_mul_of_nonneg_right hl' hw).trans hx'
  rw [mul_assoc] at hx₁ hx₂
  have hhi := le_of_mul_le_mul_left hx₁ (pow_pos (sub_pos.mpr hd') k)
  have hlow := le_of_mul_le_mul_left hx₂ (pow_pos (add_pos hc hδ) k)
  change |x - M*w| ≤ η*w
  exact abs_le.mpr ⟨by linarith only [hlow], by linarith only [hhi]⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.stability131
