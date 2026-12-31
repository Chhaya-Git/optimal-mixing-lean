module
public import Envelope90

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α] [Nonempty V]

/-- The tested set may be selected from the graph. K is the minimum
size of the initial tested set and Wℓ the cap on its truncated sum.
The bound already accounts for the choice of that set. -/
theorem truncated_profile {d M : ℕ} (c : V → α) (blank : α) (F : Finset V) (K W : ℝ)
    (h : Fintype.card V*d = 2*M) (hn : 4*(d+1) ≤ Fintype.card V)
    (hf : ∀ z ∈ F, c z ≠ blank)
    {Q m : ℕ} (hp : Fintype.card α = m+2) (hr : m ≤ Q)
    (hQ : 32 ≤ Q) (hd : Q ≤ d) (ht : scaleD d Q / Q ≤ 1/1000)
    {ℓ C₀ : ℝ} (hl : 20 ≤ log ℓ) (hl0 : 0 < ℓ)
    (hdℓ : 8*ℓ ≤ d) (ha : ℓ/2 ≤ (d:ℝ)/Q) (ha' : (d:ℝ)/Q ≤ ℓ)
    (hb : fractionOf (exterior c blank) ≤ C₀/ℓ) (hc : 4*C₀ ≤ log ℓ)
    (hj : (Q:ℝ)-m ≤ (((3*(Q+1)+3)/4 : ℕ):ℝ)*fractionOf (exterior c blank)) :
    EnsembleY50.uniform d (truncatedEvent d c blank F K W ℓ) ≤
      exp (3*ℓ*((Fintype.card V : ℝ)-(K-W)) + Fintype.card V*exp (-(3*ℓ))) *
        (exp (4*(d:ℝ)^2+W*ℓ) * (properCost c blank M *
          exp (profileExponent d Q ℓ c blank F (K-W)))) := by
  have hm : 0 < M := by
    have hx := Nat.mul_pos (Fintype.card_pos (α:=V)) (show 0 < d by omega)
    omega
  have hcost : 0 ≤ properCost c blank M :=
    (show 0 ≤ SlotsBF50.prob (d:=d) (m:=M)
      (SlotsBF50.succeeds (profileAllowed blank) (profile c F ∅)) from
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      (proper_profile_upper c blank F ∅ h hm (by omega))
  let T := exp (4*(d:ℝ)^2+W*ℓ) * (properCost c blank M *
    exp (profileExponent d Q ℓ c blank F (K-W)))
  have hT : 0 ≤ T := by unfold T; positivity
  apply (sum_tested_sets d c blank F hl0).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (candidate_count c blank (K-W) (show 0 ≤ 3*ℓ by positivity)) hT)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro Y hy
  obtain ⟨hy',hsize⟩ := (mem_filter.mp hy).2
  refine (fixed_profile c blank F Y (W*ℓ) h hn hy' hf hp hr hQ hd ht hl hl0 hdℓ ha ha'
    hb hc hj).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (scalar_uniform c blank F Y (by omega : 0 < Q) hd (by linarith only [hl]) hsize)
    hcost) (exp_pos _).le

end PaperB.Penalty87
#print axioms PaperB.Penalty87.truncated_profile
