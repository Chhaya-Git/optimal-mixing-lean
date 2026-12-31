module
public import Parameters91
public import SpectrumBX50

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Real EnsembleY50
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    {d M Q m : ℕ} {ℓ C₀ B : ℝ}

namespace BandData
variable (a : BandData V d M Q ℓ C₀ B)
include a

theorem spectrum :
    uniform d (fun G : Network V => ¬ Centred45.residual G d) ≤
      8*(d:ℝ)^3/Fintype.card V := by
  have h : 10^36 ≤ ℓ := by
    calc
      (10:ℝ)^36 ≤ exp 10 ^ 36 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [add_one_le_exp (10:ℝ)]) _
      _ = exp (↑(36:ℕ)*10) := (exp_nat_mul _ _).symm
      _ ≤ exp (log ℓ) := exp_le_exp.mpr (by norm_num; linarith only [a.large,a.nonneg])
      _ = ℓ := exp_log a.pos
  have hn : (d:ℝ)^6 ≤ Fintype.card V :=
    (le_mul_of_one_le_right (by positivity) (show 1 ≤ ℓ by linarith only [a.ell_large])).trans a.size
  exact SpectrumBX50.direct a.degree h hn ⟨M,by rw [a.edges,two_mul]⟩

theorem single_palette [Nonempty V] (blank : α) (hp : Fintype.card α = m+2)
    (hm : 1 ≤ m) (hr : m ≤ Q) :
    uniform d (fun G : Network V => Centred45.residual G d ∧
      ¬countProperty d Q m ℓ C₀ B blank G) ≤ exp (-(Fintype.card V:ℝ)/(2*((Q:ℝ)+1))) := by
  have A := a.setup hp hm hr
  have hqd := a.ratios.2.1
  have hq : 1 ≤ (Q:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) Q]
  have hn := Nat.cast_nonneg (α:=ℝ) (Fintype.card V)
  have hcap := allowance_size hn hq hqd a.ell_large
  have hcost := allowance_cost hn hq hqd a.ell_large
  have he := small_exp91 hq hqd a.degree (by linarith only [a.ell_large,A.degree])
  have ho := overhead_range a.ell_large (huge_degree a.degree a.ell_large)
    a.degree (by positivity) hqd a.size
  refine le_trans (uniform_sub d ?_) (A.exponential blank ho he hcost)
  intro G h
  by_contra! hg
  exact h.2 (A.passes a.room hcap blank G h.1 hg)

end BandData
end PaperB.Penalty87
#print axioms PaperB.Penalty87.BandData.spectrum
#print axioms PaperB.Penalty87.BandData.single_palette
