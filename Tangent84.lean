module
public import Concave84
public import Derivative84

@[expose] public section

/-! The signed tangent at the exact mass k / Q. -/
noncomputable section
namespace PaperB.Draw84
open PaperB.Coverage84 Real

theorem cover_pos {d k : ℕ} (hk : 0 < k) (hd : k ≤ d)
    {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) : 0 < cover (z / (k:ℝ)) d k := by
  rw [← binE_p_eq_cover]
  exact binE_pos d _ (p_nonneg hk) (p_pos hk hd) hz hz'

/-- P is the probability of hitting all k required names in d trials.
Each trial is blank with probability 1−z, otherwise a uniform name. -/
def P (d k : ℕ) (z : ℝ) := cover (z / (k:ℝ)) d k

theorem exact_tangent {d k Q : ℕ} (hk : 0 < k) (hkQ : k ≤ Q) (hQ : 2 ≤ Q)
    (hd : k ≤ d) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    let x := 1/(Q:ℝ)
    let z₀ := (k:ℝ)/Q
    let b := (d:ℝ)*(1-x)^(d-1) * cover (1/((Q:ℝ)-1)) (d-1) (k-1) / cover x d k
    0 < P d k z ∧ 0 < cover x d k ∧
    HasDerivAt (fun w => log (P d k w)) b z₀ ∧
    log (P d k z) ≤ log (cover x d k) + b * (z-z₀) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq' : (0:ℝ) < Q := by linarith
  have hq1 : (1:ℝ)/Q ≠ 1 := ne_of_lt ((div_lt_one hq').mpr (by linarith))
  have hq2 : (1:ℝ) / Q / (1-1/(Q:ℝ)) = 1/((Q:ℝ)-1) := by
    have hne : (Q:ℝ)-1 ≠ 0 := by linarith
    have hne' : 1-1/(Q:ℝ) ≠ 0 := sub_ne_zero.mpr hq1.symm
    field_simp
  let u := ((m:ℝ)+1)/Q
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_one hq').mpr (by exact_mod_cast hkQ)
  have hx : u/((m:ℝ)+1) = 1/(Q:ℝ) := by unfold u; field_simp
  have h := log_tangent_of_logConcave n _ (p_nonneg hk) (p_mono hk)
    (p_logConcave hk) (p_pos hk hd) hz hz' hu hu'
  rw [← logSlope_eq n (fun j => p j (m+1)) u, logSlope_p n m u, binE_p_eq_cover, binE_p_eq_cover] at h
  have hpos := cover_pos hk hd hu hu'
  rw [Nat.cast_succ] at hpos
  have hder := hasDerivAt_log_cover n m u hpos
  simp only [Nat.cast_succ, hx, cover_sub_succ hq1 n m, hq2,
    ← mul_assoc] at h hder hpos
  refine ⟨cover_pos hk hd hz hz',hpos,?_,?_⟩
  · simpa only [P, Nat.cast_succ, Nat.succ_sub_one] using hder
  · simpa only [P, Nat.cast_succ, Nat.succ_sub_one] using h

end PaperB.Draw84
#print axioms PaperB.Draw84.exact_tangent
