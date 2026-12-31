module
public import Spectral146
public import SpectrumBX50

@[expose] public section

/-! Uniform spectral control for the second pass of the sampler. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real EnsembleY50
set_option maxHeartbeats 1600000

theorem regular_bound146 {n d : ℕ} (hd : 16 ≤ d) (hl : 10^36 ≤ log (d:ℝ))
    (hm : Even (n*d)) (hn : (d:ℝ)^6 ≤ n) :
    1 - 8*(d:ℝ)^3/n ≤ uniform d (fun G : Network (Fin n) => Centred45.residual G d) := by
  have hp : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hs : d < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact Nat.cast_lt (α:=ℝ) |>.mp ((lt_self_pow₀ hp (by decide : 1 < 6)).trans_le hn)
  have hb := SpectrumBX50.direct (V:=Fin n) (exp_log (zero_lt_one.trans hp)) hl
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at hb
  obtain ⟨m,h⟩ := hm
  have hsize : Fintype.card (Fin n)*d = 2*m := by rw [Fintype.card_fin,two_mul,h]
  have hg := EnsembleY50.positive hd hs hsize
  have hz : uniform d (fun G : Network (Fin n) => Centred45.residual G d) +
      uniform d (fun G : Network (Fin n) => ¬Centred45.residual G d) = 1 := by
    unfold uniform
    rw [← add_div,← Nat.cast_add,Finset.card_filter_add_card_filter_not,div_self hg.ne']
  exact sub_le_iff_le_add.mpr (hz.symm.le.trans (add_le_add (le_refl _) hb))

theorem regular146 : ∃ d₀ : ℕ, 16 ≤ d₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ d : ℕ, d₀ ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
    1-ε ≤ uniform d (fun G : Network (Fin n) => Centred45.residual G d) := by
  refine ⟨max 16 ⌈exp (10^36)⌉₊,le_max_left _ _,?_⟩
  intro ε he
  refine ⟨⌈64/ε^2⌉₊,?_⟩
  intro n hn d hd hm hsize
  obtain ⟨h16,hceil⟩ := max_le_iff.mp hd
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hl := (le_log_iff_exp_le hp).mpr
    ((Nat.le_ceil (exp (10^36))).trans (Nat.cast_le.mpr hceil))
  have hs : (d:ℝ)^6 ≤ n :=
    (le_mul_of_one_le_right (by positivity) (by linarith only [hl])).trans hsize
  have hn0 : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hs
  have hN := (div_le_iff₀ (by positivity : 0 < ε^2)).mp
    ((Nat.le_ceil (64/ε^2)).trans (Nat.cast_le.mpr hn))
  refine le_trans (sub_le_sub_left ?_ 1) (regular_bound146 h16 hl hm hs)
  rw [div_le_iff₀ hn0]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hs,mul_le_mul_of_nonneg_left hN hn0.le]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.regular_bound146
#print axioms PaperB.Overlap107.regular146
