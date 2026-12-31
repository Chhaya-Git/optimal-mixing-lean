module
public import Geometric116
public import CycleSumProduct116
public import RepeatLaw116
public import EigenRadius116
public import TriangleLimit116

@[expose] public section

/-! Deterministic inputs for short-cycle conditioning. This file does
not assume the positive-rate condition or any moment asymptotics. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {d q : ℕ} {θ ℓ r : ℝ} {i j k l : Fin q}

theorem cycle_inputs116 (hq : 3 ≤ q) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10) :
    let t := theta116 d (q-1)
    let δ := delta116 q t
    let ρ := spectralRadius ℂ (op116 (show 2 ≤ q by omega) t)
    ρ ≠ ⊤ ∧ (d:ℝ)*(|t| + ρ.toReal^2) < 1/8 ∧ δ 1 = -1 ∧
    (∀ n, 2 ≤ n → 0 < 1+δ n) ∧ 0 < δ 3 ∧
    Summable (fun n : ℕ => cycleMean116 d n * δ n ^2) ∧
    Summable (fun n : ℕ => cycleMean116 d (n+3) * (log (1+δ (n+3))-δ (n+3))) ∧
    Summable (fun n : ℕ => cycleMean116 d (n+3) * log (1+δ (n+3))^2) := by
  have H := scale_of_band hq hl rfl rfl hb
  have hd : 3 ≤ d := by exact_mod_cast (show (3:ℝ) ≤ d by linarith only [H.dp,H.many])
  obtain ⟨hr,hu,hv⟩ := H.spectral_radius116 (by omega)
  exact ⟨hr,hu.trans_lt hv,trace_loop116 (by omega) _,H.walk_pos116,H.delta_three116.1,
    H.cycle_summable116,cycle_log_of_sq116 hd H.cycle_summable116⟩

theorem Scale.deterministic116 (H : Scale d q ℓ r) :
    let δ := delta116 q (theta116 d (q-1))
    ∃ L : ℝ, 0 < L ∧ HasProd (fun n : ℕ =>
      (1+δ (n+3)) ^ cycleMean116 d (n+3) * exp (-cycleMean116 d (n+3)*δ (n+3))) L := by
  have hd : 3 ≤ d := by exact_mod_cast (show (3:ℝ) ≤ d by linarith only [H.dp,H.many])
  exact cycle_product116 hd H.cycle_summable116 (fun n hn => H.walk_pos116 n (by omega))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cycle_inputs116
#print axioms PaperB.Overlap107.Scale.deterministic116
