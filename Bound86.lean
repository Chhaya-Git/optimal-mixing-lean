module
public import Finite86
public import Equal86

@[expose] public section
noncomputable section
namespace PaperB.Draw84
open Finset Real

/-- Summing the finite bounds, with no additive loss for the full set of names. -/
theorem finite_log {Q d : ℕ} (hQ : 2 ≤ Q) (hd : Q ≤ d)
    (ht : (d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q ≤ 1/20) (k : ℕ) (hk : k ≤ Q) :
    let a := (1-1/(Q:ℝ))^d
    let t := (d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q
    log (cover (1/(Q:ℝ)) d k) - log (p d Q) ∈
      Set.Icc (((Q:ℝ)-k)*a) (((Q:ℝ)-k)*(a*(1+10*t))) := by
  induction hk using Nat.decreasingInduction with
  | self => simp [p]
  | of_succ j hj ih =>
    obtain ⟨_,_,_,lo,hi⟩ := finite_ratio hQ hd hj ht
    obtain ⟨ilo,ihi⟩ := ih
    push_cast at ilo ihi
    constructor
    · linarith only [ilo,lo]
    · linarith only [ihi,hi]

/-- Finite signed tangent with the full-coverage baseline. The same
coefficient works on both sides of the point of tangency. -/
theorem finite_tangent {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {z : ℝ} (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (he : ∑ i, w i = z) (hz0 : 0 < z) (hz : z ≤ 1) {d Q : ℕ}
    (hkQ : Fintype.card α ≤ Q) (hQ : 2 ≤ Q) (hd : Q ≤ d)
    (ht : (d:ℝ)*(1-1/(Q:ℝ))^(d-1)/Q ≤ 1/20)
    (hpos : 0 < mixed z (List.replicate d w) univ) :
    let k := Fintype.card α
    let a := (1-1/(Q:ℝ))^d
    let D := (d:ℝ)*(1-1/(Q:ℝ))^(d-1)
    let t := D/Q
    let R := cover (1/((Q:ℝ)-1)) (d-1) (k-1) / cover (1/(Q:ℝ)) d k
    1 ≤ R ∧ R ≤ 1+10*t ∧
    log (mixed z (List.replicate d w) univ) ≤ log (p d Q) +
      ((Q:ℝ)-k)*(a*(1+10*t)) + D*R*(z-(k:ℝ)/Q) := by
  have h := unequal_tangent w hw he hz0 hz hkQ hQ (hkQ.trans hd) hpos
  have upper := (finite_log hQ hd ht (Fintype.card α) hkQ).2
  have hn : 0 < Fintype.card α := Fintype.card_pos
  have rat := finite_ratio hQ hd (show Fintype.card α-1 < Q by omega) ht
  rw [Nat.sub_add_cancel hn] at rat
  obtain ⟨hB,hlo,hhi,_⟩ := rat
  refine ⟨(one_le_div hB).mpr hlo, (div_le_iff₀ hB).mpr hhi, ?_⟩
  apply h.trans
  apply add_le_add
  · linarith only [upper]
  · exact le_of_eq (by rw [mul_div_assoc])

end PaperB.Draw84
#print axioms PaperB.Draw84.finite_log
#print axioms PaperB.Draw84.finite_tangent
