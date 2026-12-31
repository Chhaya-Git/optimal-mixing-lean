module
public import Pass91
public import Ratios91
public import BandScale91
public import Gain91
public import Scale91
public import Huge91
public import Growth91

@[expose] public section
noncomputable section
namespace PaperB.Penalty87
open Real PaperB.Draw84
variable {V α : Type*} [Fintype V] [Fintype α]
    {d M Q m : ℕ} {ℓ C₀ B : ℝ}

/-- Explicit sufficient range for the upper side of the transition.
The variable ℓ is log d and Q+1 is the full palette size. -/
structure BandData (V : Type*) [Fintype V] (d M Q : ℕ) (ℓ C₀ B : ℝ) : Prop where
  edges : Fintype.card V*d = 2*M
  size : (d:ℝ)^6*ℓ ≤ Fintype.card V
  degree : exp ℓ = (d:ℝ)
  pos : 0 < ℓ
  nonneg : 0 ≤ B
  large : 600*(1+2*B) ≤ log ℓ
  exterior : 4*C₀ ≤ log ℓ
  band : |(d:ℝ)/((Q:ℝ)+1) - (ℓ - 2*log ℓ + log 2)| ≤ 1/10
  rare : Draw84.rate d (Q+1) ≤ -1/((Q:ℝ)+1)

namespace BandData
variable (a : BandData V d M Q ℓ C₀ B)
include a

theorem log_large : 20 ≤ log ℓ := by linarith only [a.nonneg,a.large]

theorem ell_large : 220 ≤ ℓ := by
  linarith only [a.nonneg,a.large,log_le_sub_one_of_pos a.pos]

theorem room : 20*C₀ ≤ ℓ := by
  have hl := log_le_sub_one_of_pos (show 0 < ℓ/10 from div_pos a.pos (by norm_num))
  rw [log_div a.pos.ne' (by norm_num)] at hl
  linarith only [hl,a.exterior,a.ell_large,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

theorem ratios :
    32 ≤ (Q:ℝ) ∧ (Q:ℝ)+1 ≤ d ∧ 10*(d:ℝ) ≤ (Q:ℝ)^2-1 ∧
      1000*ℓ^2 ≤ Q ∧ ℓ/2 ≤ (d:ℝ)/Q ∧ (d:ℝ)/Q ≤ ℓ :=
  band_ratios (Nat.cast_nonneg _) a.ell_large a.log_large (huge_degree a.degree a.ell_large) a.band

theorem setup (hp : Fintype.card α = m+2) (hm : 1 ≤ m) (hr : m ≤ Q) :
    CountSetup V α d M Q m ℓ C₀ B (exceptionCap V d Q ℓ) := by
  obtain ⟨h32,hqd,h10,h1000,hlo,hhi⟩ := a.ratios
  have h₁ : 32 ≤ Q := by exact_mod_cast h32
  have h₂ : Q+1 ≤ d := by exact_mod_cast hqd
  have hd : 0 < (d:ℝ) := a.degree ▸ exp_pos ℓ
  have hq0 : 0 < (Q:ℝ) := by linarith
  have hq1 : 1 ≤ (Q:ℝ)+1 := by linarith
  have hD := band_scale hd (by linarith only [h32] : 2 ≤ (Q:ℝ)) a.pos a.degree
    h10 hqd a.band (scale_sandwich (by omega) h₂)
  refine ⟨a.edges,?_,hp,hm,hr,h₁,by omega,?_,a.log_large,a.pos,
    huge_linear a.degree a.ell_large,hlo,hhi,a.exterior,?_,
    gain_scale91 a.nonneg a.pos a.large hD.1,
    gain_strength91 a.nonneg hhi a.pos a.large hD.1,?_,a.rare,a.nonneg,
    allowance_nonneg (Nat.cast_nonneg _) hq1 hqd a.ell_large⟩
  · exact_mod_cast size_range a.ell_large (huge_degree a.degree a.ell_large) a.size
  · rw [div_le_iff₀ hq0]
    linarith only [h1000,hD.2]
  · exact (log_le_log (by positivity) hqd).trans_eq (by rw [← a.degree,log_exp])
  · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD.2 (by norm_num : (0:ℝ) ≤ 5))
      (sqrt_nonneg _)).trans (huge_cost a.degree a.ell_large)

end BandData
end PaperB.Penalty87
#print axioms PaperB.Penalty87.BandData.setup
