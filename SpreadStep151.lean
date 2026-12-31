module
public import Main149

@[expose] public section

/-! A one-step conditional variance bound using the value at the input
as a centre. The affine inequality averages first over colours and
then over the site of the update. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1300000

private theorem average_affine151 {I : Type} (S : Finset I)
    (hn : 0 < (S.card:ℝ)) (g f : I → ℝ) (a b : ℝ)
    (h : ∀ i ∈ S, g i ≤ a + b * f i) :
    (∑ i ∈ S, g i) / S.card ≤ a + b * ((∑ i ∈ S, f i) / S.card) := by
  refine (div_le_div_of_nonneg_right (sum_le_sum h) hn.le).trans_eq ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,add_div,
    mul_div_cancel_left₀ _ hn.ne',mul_div_assoc]

variable {V C : Type} [Fintype V] [Fintype C] {G : Network V}

theorem spread_step151 (hn : 0 < Fintype.card V)
    {f g : G.State C → ℝ} {B L : ℝ} (hL : 0 ≤ L) (hf : lip139 L f)
    (hg : ∀ y, g y - (f y)^2 ≤ B) (x : G.State C) :
    G.heat g x - (G.heat f x)^2 ≤ B + L^2 := by
  have hp (v : V) (i : C) : ham139 (G.paint v x i) x ≤ 1 := by
    rw [ham139,sum_eq_single_of_mem v (mem_univ _)]
    · unfold miss139
      split <;> norm_num
    intro u _ hu
    rw [miss139,G.paint_off _ _ hu,ite_eq_left rfl]
  have affine : G.heat g x ≤ B + L^2 - (f x)^2 + 2*f x * G.heat f x := by
    have hu : 0 < ((univ : Finset V).card:ℝ) := by
      rw [card_univ]
      exact Nat.cast_pos.mpr hn
    unfold Network.heat
    rw [←card_univ]
    refine average_affine151 univ hu (fun v => G.draw v g x)
      (fun v => G.draw v f x) _ _ ?_
    intro v _
    refine average_affine151 (G.legal v x) (G.size_pos v x)
      (fun i => g (G.paint v x i)) (fun i => f (G.paint v x i)) _ _ ?_
    intro i _
    have h := (hf (G.paint v x i) x).trans (mul_le_of_le_one_right hL (hp v i))
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    linarith only [hs,hg (G.paint v x i)]
  linarith only [affine,sq_nonneg (f x - G.heat f x)]

/-- Summing the conditional variance costs allows arbitrary bounds
on the Lipschitz constants of the iterates. -/
theorem spread_sum151 (hn : 0 < Fintype.card V) {f : G.State C → ℝ}
    (L : ℕ → ℝ) (hL : ∀ i, 0 ≤ L i) (hf : ∀ i, lip139 (L i) (G.heat^[i] f))
    (k : ℕ) (x : G.State C) :
    G.heat^[k] (fun y => f y ^ 2) x - (G.heat^[k] f x)^2 ≤ ∑ i ∈ range k, (L i)^2 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',sum_range_succ]
    exact spread_step151 hn (hL k) (hf k) ih x

theorem spread_of151 (hn : 0 < Fintype.card V) {f : G.State C → ℝ}
    {r : ℝ} (hr : 1 ≤ r) (hf : ∀ i : ℕ, lip139 (r^i) (G.heat^[i] f))
    (k : ℕ) (x : G.State C) :
    G.heat^[k] (fun y => f y ^ 2) x - (G.heat^[k] f x)^2 ≤ (k:ℝ) * (r^k)^2 := by
  have hnn (i : ℕ) : 0 ≤ r^i := pow_nonneg (zero_le_one.trans hr) _
  refine (spread_sum151 hn _ hnn hf k x).trans ?_
  calc
    _ ≤ ∑ _i ∈ range k, (r^k)^2 := sum_le_sum fun i hi =>
      pow_le_pow_left₀ (hnn i) (pow_le_pow_right₀ hr (mem_range.mp hi).le) _
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.spread_step151
#print axioms PaperB.Overlap107.spread_sum151
#print axioms PaperB.Overlap107.spread_of151
