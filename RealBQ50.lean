module
public import RawBQ50

@[expose] public section

/-! A signed fractional test at height k, with one quadratic charge on the right. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50
namespace RealBQ50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r x D A B L z : ℝ}

open MaskBQ50 RawBQ50

theorem weighted (hl : 0 ≤ ℓ) (hk : 1 ≤ k) (H : CodeBP50.test d k ℓ G)
    (hp : ∀ i, |p i| ≤ 1)
    (hy : ∀ i, 0 ≤ y i) (hy' : ∀ i, y i ≤ 1)
    (hu : ∀ i, |u i| ≤ k) (hu' : ∀ i, u i ≠ 0 → 1 ≤ |u i|) :
    form G (d/(Fintype.card V:ℝ)) p (fun i => y i*u i) ≤
      cost ℓ (d/(Fintype.card V:ℝ)) k (mass p) (2*∑ i, y i*u i^2) (mass p+∑ i, y i) := by
  choose t a ht using (fun i => represent hk (hy i) (hu i) (hu' i))
  have he := raw hl H (fun i => colorSign (p i)) t (fun i => abs_nonneg (p i)) hp
    (fun i => (ht i).1) (fun i => (ht i).2.1.trans (hy' i))
  have hp' : (fun i => |p i| * CodeBP50.sign (colorSign (p i))) = p := funext fun _ => RawBQ50.sign _
  have ha' : (fun i => a i*value (t i)) = (fun i => y i*u i) :=
    funext fun i => (ht i).2.2.1
  rw [hp',ha'] at he
  refine he.trans ?_
  unfold cost mass
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · exact sum_le_sum fun i _ => (ht i).2.1
  rw [mul_sum]
  exact sum_le_sum fun i _ => (ht i).2.2.2

end RealBQ50
#print axioms RealBQ50.weighted
