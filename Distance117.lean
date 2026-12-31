module
public import Row117
public import WordMean107

@[expose] public section

/-! Squared deviation and entrywise radius for directed edge profiles. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}
  {M : ℝ} {x : C → ℝ} {P : C → (Fin d → C) → ℝ}

def shift117 (M : ℝ) (x : C → ℝ) (P : C → (Fin d → C) → ℝ) (a b : C) :=
  x a * freq (P a) b - 1/M

def energy117 (N : C → Finset C) (M : ℝ) (x : C → ℝ) (P : C → (Fin d → C) → ℝ) :=
  normSq117 N (shift117 M x P)

def close117 (N : C → Finset C) (M : ℝ) (x : C → ℝ) (P : C → (Fin d → C) → ℝ)
    (r : ℝ) := ∀ i j, j ∈ N i → |shift117 M x P i j| < r

theorem energy_far117 {r : ℝ} (hr : 0 ≤ r) (hf : ¬close117 N M x P r) :
    r^2 ≤ energy117 N M x P := by
  unfold close117 at hf
  push Not at hf
  obtain ⟨i,j,hj,hl⟩ := hf
  unfold energy117 normSq117
  refine le_trans ?_ (single_le_sum (f:=fun a => ∑ b ∈ N a, (shift117 M x P a b)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  refine le_trans ?_ (single_le_sum (f:=fun b => (shift117 M x P i b)^2)
    (fun _ _ => sq_nonneg _) hj)
  simpa only [sq_abs] using pow_le_pow_left₀ hr hl 2

end PaperB.Overlap107
#print axioms PaperB.Overlap107.energy_far117
