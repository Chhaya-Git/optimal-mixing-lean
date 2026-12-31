module
public import Weights131
public import Port131

@[expose] public section

/-! Normalize the two multiplicity bounds by the same power of the
number of vertices and by a common nonnegative denominator. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1700000

theorem rescale131 {n d q : ℕ} {K : Type} [Fintype K] (h : Even (n*d))
    (ρ : Equiv.Perm K) (f : Fin n → marked118 (Fin q) d)
    (hf : ∀ v, validOne114 (f v).1 (f v).2) {c δ D : ℝ}
    (hn : 0 < n) (hc : 2*δ < c) (hd : 0 ≤ D) (hk : 2*(Fintype.card K:ℝ) ≤ δ*n)
    (hb : ∀ z, |((univ.filter fun w => ports115 f w = ports115 f z).card:ℝ) / n - c| < δ) :
    let k := Fintype.card K
    let x := volume130 (deal125 h) ρ f / D
    let y := (compatible130 ρ f:ℝ)/(n:ℝ)^k
    let w := choices130 (deal125 h) Prod.swap (ports115 f) / D
    (c-2*δ)^k * x ≤ y*w ∧ y*w ≤ (c+δ)^k * x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ (c-2*δ)*n := mul_nonneg (sub_nonneg.mpr hc.le) hn'.le
  have hh := compatible_bounds130 (U := (c+δ)*n) (deal125 h) ρ f hf hl (by
    intro z
    obtain ⟨h1,h2⟩ := abs_lt.mp (hb z)
    have hg := (lt_div_iff₀ hn').mp (lt_sub_iff_add_lt.mp h1)
    have hu := (div_lt_iff₀ hn').mp (sub_lt_iff_lt_add.mp h2)
    constructor <;> linarith)
  dsimp only
  have hp : 0 < (n:ℝ)^Fintype.card K := by positivity
  have divide (u v : ℝ) (ha : u ≤ v) : u/(n:ℝ)^Fintype.card K/D ≤ v/(n:ℝ)^Fintype.card K/D :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ha hp.le) hd
  have he (a b : ℝ) : (a*n)^Fintype.card K*b/(n:ℝ)^Fintype.card K/D =
      a^Fintype.card K*(b/D) := by
    rw [mul_pow,mul_right_comm,mul_div_cancel_right₀ _ hp.ne',mul_div_assoc]
  have hw (a b : ℝ) : a*b/(n:ℝ)^Fintype.card K/D = a/(n:ℝ)^Fintype.card K*(b/D) := by
    rw [← div_mul_eq_mul_div, mul_div_assoc]
  have hlo := divide _ _ hh.1
  have hup := divide _ _ hh.2
  rw [he,hw] at hlo
  rw [he,hw] at hup
  exact ⟨hlo,hup⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.rescale131
