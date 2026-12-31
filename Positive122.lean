module
public import ComplexBounds121
public import Main119

@[expose] public section

/-! On a sufficiently small Fourier cube the argument of the n-th
power stays controlled, while the real part before taking the power
has loss at most 1/(100 n). -/
noncomputable section
open scoped Classical Real
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000

theorem positive_scalar122 {n : ℕ} (hn : 0 < n) {z : ℂ} {s : ℝ}
    (hs : 0 ≤ s) (hb : s * √(n:ℝ) ≤ 1/10) (hr : 1 - s^2 ≤ z.re)
    (hi : |z.im| ≤ s^3) : 1/4 ≤ (z^n).re := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hh : s^2 * n ≤ (1/10:ℝ)^2 := by
    have h := pow_le_pow_left₀ (by positivity) hb 2
    rw [mul_pow,sq_sqrt (by positivity)] at h
    exact h
  have hs' : s^2 ≤ (1/10:ℝ)^2 :=
    (le_mul_of_one_le_right (sq_nonneg _) hn').trans hh
  have hz : 1/2 ≤ z.re := by linarith only [hs',hr]
  have hzi : (n:ℝ)*|z.im| ≤ 1/10 := by
    have h1 : s ≤ 1 := by nlinarith only [hs']
    calc
      _ ≤ n*s^3 := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = s^2 * n * s := by ring
      _ ≤ s^2 * n := mul_le_of_le_one_right (by positivity) h1
      _ ≤ 1/10 := by linarith only [hh]
  have hp := one_add_mul_le_pow (show -2 ≤ -(s^2) by linarith only [hs']) n
  have hl : (1+ -(s^2))^n ≤ z.re^n :=
    pow_le_pow_left₀ (by linarith only [hs']) (by linarith only [hr]) n
  linarith only [positive_re121 hz hzi,hp,hl,hh]

theorem positive122 {C : Type} [Fintype C] {N : C → Finset C} {d : ℕ}
    {μ : marked118 C d → ℝ} {A : ℝ} (hA : 0 < A)
    (h : ∀ u : reps118 N → ℝ,
      let z := series118 N μ (fun e => Complex.exp (u e * Complex.I))
      1 - (A*‖u‖)^2 ≤ z.re ∧ |z.im| ≤ (A*‖u‖)^3) :
    ∃ K : ℕ, d < K ∧ Even K ∧ ∀ (n : ℕ), 0 < n →
      ∀ u : reps118 N → ℝ, ‖u‖ ≤ 2*Real.pi/((K:ℝ)*√(n:ℝ)) →
      1/4 ≤ (series118 N μ (fun e => Complex.exp (u e * Complex.I)) ^ n).re := by
  let k := d + 1 + ⌈20*π*A⌉₊
  let K := k+k
  have hk : d < K := by unfold K k; omega
  have hK : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have hkp : 20*π*A ≤ (K:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by unfold K k; omega))
  refine ⟨K,hk,⟨k,rfl⟩,?_⟩
  intro n hn u hu
  refine positive_scalar122 hn (by positivity : 0 ≤ A*‖u‖) ?_ (h u).1 (h u).2
  have hm := (le_div_iff₀ (by positivity)).mp hu
  apply le_of_mul_le_mul_right _ hK
  linarith only [mul_le_mul_of_nonneg_left hm hA.le,hkp]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.positive_scalar122
#print axioms PaperB.Overlap107.positive122
