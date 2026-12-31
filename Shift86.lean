module
public import Tangent84

@[expose] public section
noncomputable section
namespace PaperB.Draw84
open Real
/-- The change in log probability on making each of j labels slightly
more likely is controlled by the preceding derivative ratio. -/
theorem shift_log {Q d j : ℕ} (hQ : 2 ≤ Q) (hd : Q ≤ d) (hj : j < Q)
    (hprev : j ≠ 0 → cover (1/((Q:ℝ)-1)) (d-1) (j-1) ≤ 2*cover (1/(Q:ℝ)) d j) :
    0 < cover (1/(Q:ℝ)) d j ∧ 0 < cover (1/((Q:ℝ)-1)) d j ∧
    log (cover (1/((Q:ℝ)-1)) d j) ≤ log (cover (1/(Q:ℝ)) d j) +
      2*((d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q) := by
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0:ℝ) < Q := by linarith
  have hq1 : (0:ℝ) < (Q:ℝ)-1 := by linarith
  have hx : (0:ℝ) ≤ 1-1/(Q:ℝ) := sub_nonneg.mpr ((div_le_one hq0).mpr (by linarith))
  let D := (d:ℝ)*(1-1/(Q:ℝ))^(d-1)
  have hD : 0 ≤ D := by unfold D; positivity
  by_cases h : j = 0
  · subst j
    simp only [cover_empty, zero_lt_one, true_and]
    exact le_add_of_nonneg_right (by positivity)
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hj1 : (j:ℝ) ≤ (Q:ℝ)-1 := by
    rw [le_sub_iff_add_le]; exact_mod_cast hj
  have hz := div_pos hj0 hq1
  have hr := exact_tangent (Nat.pos_of_ne_zero h) hj.le hQ (hj.le.trans hd)
    hz ((div_le_one hq1).mpr hj1)
  have he : P d j ((j:ℝ)/((Q:ℝ)-1)) = cover (1/((Q:ℝ)-1)) d j := by
    unfold P; congr 1; field_simp
  obtain ⟨hu,hb,_,ht⟩ := hr
  rw [he] at hu ht
  refine ⟨hb,hu,ht.trans (add_le_add le_rfl ?_)⟩
  have hdelta : 0 ≤ (j:ℝ)/((Q:ℝ)-1) - j/Q :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left hj0.le hq1 (by linarith))
  have hdelta' : (j:ℝ)/((Q:ℝ)-1) - j/Q ≤ 1/(Q:ℝ) := by
    field_simp
    linarith
  have hr' : D * cover (1/((Q:ℝ)-1)) (d-1) (j-1) / cover (1/(Q:ℝ)) d j ≤ D*2 :=
    (div_le_iff₀ hb).mpr ((mul_le_mul_of_nonneg_left (hprev h) hD).trans_eq (by ring))
  exact (mul_le_mul hr' hdelta' hdelta (by positivity)).trans_eq (by unfold D; ring)

end PaperB.Draw84
#print axioms PaperB.Draw84.shift_log
