module
public import Positive119

@[expose] public section

/-! A positive definite homogeneous quadratic has a uniform lower bound
on the unit sphere. Applied to the difference of two independent
increments, this gives a bound uniform over the Fourier direction. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1800000

theorem coercive119 {B : Type} [Fintype B] {Q : (B → ℝ) → ℝ}
    (hc : Continuous Q) (hp : ∀ u, u ≠ 0 → 0 < Q u)
    (hs : ∀ (r : ℝ) u, Q (r • u) = r^2 * Q u) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, c * ‖u‖^2 ≤ Q u := by
  let S := Metric.sphere (0 : B → ℝ) 1
  have hu : ∃ c : ℝ, 0 < c ∧ ∀ v ∈ S, c ≤ Q v := by
    by_cases hn : S.Nonempty
    · have hk : IsCompact S := isCompact_sphere _ _
      obtain ⟨v,hv,hm⟩ := hk.exists_isMinOn hn hc.continuousOn
      have hz : v ≠ 0 := by
        intro h
        simp [S,h] at hv
      exact ⟨Q v,hp v hz,fun _ h => hm h⟩
    exact ⟨1,one_pos,fun v hv => (hn ⟨v,hv⟩).elim⟩
  obtain ⟨c,hc',hl⟩ := hu
  refine ⟨c,hc',fun u => ?_⟩
  by_cases h : u = 0
  · have hz : Q 0 = 0 := by simpa using hs 0 0
    simp [h,hz]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr h
  have hv : ‖u‖⁻¹ • u ∈ S := by
    rw [show S = Metric.sphere (0 : B → ℝ) 1 from rfl,Metric.mem_sphere,dist_zero_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have hm := hl _ hv
  rw [hs,inv_pow,inv_mul_eq_div] at hm
  exact (le_div_iff₀ (pow_pos hn _)).mp hm

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {E : C → (Fin d → C) → Prop} {μ : marked118 C d → ℝ}

theorem spread119 (hs : ∀ a b, b ∈ N a ↔ a ∈ N b)
    (hc : ∀ a b, ∃ c, c ∈ N a ∧ c ∈ N b) (hsp : spare118 d N E)
    (hm : Law μ) (hp : ∀ a z, E a z → 0 < μ (a,z)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : reps118 N → ℝ, c * ‖u‖^2 ≤
      ∑ a, ∑ b, μ a * μ b * ((∑ e, u e * (increment118 N a e : ℝ)) -
        (∑ e, u e * (increment118 N b e : ℝ)))^2 := by
  apply coercive119
  · fun_prop
  · intro u hu
    rw [sum_comm]
    have he (b : marked118 C d) :
        (∑ a, μ a * μ b * ((∑ e, u e * (increment118 N a e : ℝ)) -
          (∑ e, u e * (increment118 N b e : ℝ)))^2) =
        μ b * ∑ a, μ a * ((∑ e, u e * (increment118 N a e : ℝ)) -
          (∑ e, u e * (increment118 N b e : ℝ)))^2 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [he]
    obtain ⟨b,hb⟩ := hm.some_pos
    exact sum_pos' (fun a _ => mul_nonneg (hm.nn a) (positive119 hs hc hsp hm hp u hu _).le)
      ⟨b,mem_univ _,mul_pos hb (positive119 hs hc hsp hm hp u hu _)⟩
  intro r u
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,←mul_sub,mul_pow]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.coercive119
#print axioms PaperB.Overlap107.spread119
