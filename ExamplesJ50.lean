module
public import ErrorJ50

@[expose] public section

/-! Explicit parameters meet the scalar conditions for arbitrarily large degrees. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TailO50 MeanO50 CostL50 ScopeH50 RangeF50 RegimeF50
namespace ExamplesJ50
set_option maxHeartbeats 1600000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I]
  {i j : C} {d n k q m J : ℕ} {ℓ β p r s : ℝ}
open PaletteJ50 BlocksJ50 PaperB.Network

theorem auxiliary (H : Data n d ℓ) :
    ∃ (κ α c δ : ℝ) (h : ℕ), 0 < length n d ℓ ∧ 2*ChoicesM50.threshold ℓ ≤ h ∧
      0 < c ∧ 0 < δ ∧ (h:ℝ) ≤ ℓ^2 ∧ 10000 ≤ κ ∧ κ ≤ ℓ ∧ α ≤ 1/64 ∧
      800*κ*c ≤ α ∧ 4*exp ℓ^2 ≤ (block d:ℝ) ∧
      δ ≤ Allowance50.cutoff n (exp ℓ) ℓ := by
  have hn := H.hn
  have hp := H.hℓ
  have hu : 0 < log ℓ := by linarith [(DensityM50.logarithm H).1]
  refine ⟨10000,1/64,1/(64*800*10000),Allowance50.cutoff n (exp ℓ) ℓ,
    2*ChoicesM50.threshold ℓ,positive H,le_rfl,by positivity,by unfold Allowance50.cutoff; positivity,
    ?_,le_rfl,by linarith [H.min],le_rfl,by norm_num,payment H,le_rfl⟩
  have hd : 2*ℓ/log ℓ ≤ 2*ℓ := div_le_self (by positivity) (DensityM50.logarithm H).1
  have hs : (ChoicesM50.threshold ℓ:ℝ) < 2*ℓ/log ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
  push_cast
  nlinarith [H.hl]

theorem arbitrarily_large (D : ℕ) :
    ∃ (n d : ℕ) (ℓ : ℝ), D ≤ d ∧ Even (n*d) ∧ (d:ℝ)^12 ≤ n ∧
      Regime n d (palette d ℓ) (block d) (length n d ℓ) ℓ 20 ∧
      fraction_error n d ℓ ≤ 8/(d:ℝ) ∧ 8/(d:ℝ) < 1 := by
  obtain ⟨d,hd⟩ := exists_nat_gt (max (D:ℝ) (exp (max (10^36) (PresetF50.T 20))))
  obtain ⟨hD,he⟩ := max_lt_iff.mp hd
  have hp := (exp_pos _).trans he
  obtain ⟨hl,hc⟩ := max_lt_iff.mp ((lt_log_iff_exp_lt hp).mpr he)
  have ht : 10^36 ≤ (d:ℝ) := by linarith [add_one_le_exp (log d),exp_log hp]
  let n := 2*d^12
  have hs : (d:ℝ)^12 ≤ n := by unfold n; push_cast; linarith [pow_pos hp 12]
  have hu : 1 ≤ (d:ℝ) := by linarith
  have H : Data n d (log d) :=
    ⟨hl.le,exp_log hp,(pow_le_pow_right₀ hu (by decide : 2 ≤ 12)).trans hs⟩
  exact ⟨n,d,log d,Nat.cast_le.mp hD.le,⟨d^12*d,by unfold n; ring⟩,hs,
    regime H ((pow_le_pow_right₀ hu (by decide : 6 ≤ 12)).trans hs) hc.le,ErrorJ50.error H hs,
    (div_lt_one hp).mpr (by linarith)⟩

end ExamplesJ50
#print axioms ExamplesJ50.auxiliary
#print axioms ExamplesJ50.arbitrarily_large
