module
public import Budget97
public import Rate97
public import Event96

@[expose] public section

namespace PaperB.Redraw93
open Real

/-- The same numerical conditions suffice at each rung of the redraw
grid, including a final exceptional fraction rounded up to the floor. -/
theorem rule97 {n p k : ℕ} {d ℓ D B M : ℝ} (P : Ladder96 ℓ B)
    (hd : d = exp ℓ) (hl : 10^36 ≤ ℓ) (hn : d^6*ℓ ≤ n)
    (hp : 0 < p) (hlo : ℓ/2 ≤ d/p) (hup : d/p ≤ 2*ℓ)
    (hB : d/p ≤ ℓ-2*log ℓ+B) (hk : 2 ≤ k)
    (hM : 3+(d/p)/((k:ℝ)-1) ≤ M) (hD : 1 ≤ D)
    (hcost : exp (2*(B+M+10)) ≤ D) (hlog : log (32*D) ≤ ℓ/100)
    (hv : P.v = D/ℓ) (ha : ∀ j ≤ P.N, 1/((2:ℝ)^j)^50 ≤ P.a j)
    (hN : (2:ℝ)^P.N ≤ ℓ) {j : ℕ} (hj : j ≤ P.N) :
    ScheduleR50.rule n p k d ((n:ℝ)/200) (P.a j/2) (2*P.level j) := by
  have hy : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hy' := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans hN
  have h₀ : 0 < ℓ := by linarith only [hl]
  have hd₀ : 0 < d := by rw [hd]; exact exp_pos _
  obtain ⟨hA,hA'⟩ := rate97_range hl hD hlog hy hy'
  obtain ⟨ht,hR,hbudget⟩ := budget97 hd hl hn hp hlo hup hk hA hA' hM
  rw [Ladder96.level,hv]
  let A := log (32*D)+51*log ((2:ℝ)^j)
  refine ⟨A, d/p+M+A/70,
    ⟨hd₀.le,ht,hp,hk,rate97_spectral hd.symm hl hp hup (P.minfrac j hj),
      hA,hR,by positivity,rate97_small hd.symm hl hp hup hB hD hcost hy,hbudget⟩,
    rate97_margin hd.symm hl hD hy (ha j hj)⟩

end PaperB.Redraw93
#print axioms PaperB.Redraw93.rule97
