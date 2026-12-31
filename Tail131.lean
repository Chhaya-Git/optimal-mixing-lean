module
public import Bounds131

@[expose] public section

/-! Even the full polynomial bound on the number of labelled tours has
vanishing weight away from an open neighbourhood of the flat point. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Filter
set_option maxHeartbeats 1500000

theorem tail131 {d q : ℕ} (hq : 3 ≤ q) (hd : q-1 ≤ d)
    {U : Set (OneData114 d q)} (hu : IsOpen U) (hc : (oneFlat114 q,oneWord114 d) ∈ U)
    (k : ℕ) (B η a : ℝ) (hη : 0 < η) (ha : 0 < a) :
    ∀ᶠ n in evenSizes115 d, ∀ (h : Even (n*d)) (ε : ℝ),
      a ≤ exp (-((n:ℝ)*Draw84.rate d q)) * moment118 (deal125 h) q ε 1 →
      ((n:ℝ)^k * ((d:ℝ)*(d-1))^k + |B|) *
        (∑ f ∈ singleSet115 (Fin n) d q Uᶜ, weight131 h ε f) < η := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  let C := ((d:ℝ)*(d-1))^k
  have hc' : 0 ≤ C := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hd')) _
  have half (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y < η/2/(x+1)) :
      x*y < η/2 := by
    have h' := (lt_div_iff₀ (by positivity : 0 < x+1)).mp h
    nlinarith
  filter_upwards [away131 hq hd hu hc k (η/2/(C+1)) a (by positivity) ha,
    away131 hq hd hu hc 0 (η/2/(|B|+1)) a (by positivity) ha] with n hn hz
  intro h ε hm
  have hw : 0 ≤ ∑ f ∈ singleSet115 (Fin n) d q Uᶜ, weight131 h ε f :=
    sum_nonneg fun f _ => weight_nn131 h ε f
  have h1 := half C _ hc' (mul_nonneg (by positivity) hw) (hn h ε hm)
  have h2 := hz h ε hm
  rw [pow_zero, one_mul] at h2
  have h3 := half |B| _ (abs_nonneg _) hw h2
  rw [add_mul, mul_comm ((n:ℝ)^k), mul_assoc]
  exact (add_lt_add h1 h3).trans_eq (add_halves η)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.tail131
