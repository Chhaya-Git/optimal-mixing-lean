module
public import ExpandX50

@[expose] public section

/-! Bound the logarithmic moment of the directed count, including overlapping sets. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50 ExtraI50
namespace TiltX50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D F : Links V}
  {x y : V} {d n m : ℕ} {ℓ p a b u t : ℝ}
open StepX50 ExpandX50 MultiplicityP50

def w (A B : Finset V) (e : V × V) := exp (mult A B e/32)-1

omit [Fintype V] in
lemma nonnegative (A B : Finset V) (e : V × V) : 0 ≤ w A B e :=
  sub_nonneg.mpr (one_le_exp_iff.mpr (div_nonneg (MultiplicityP50.range A B e).1 (by norm_num)))

omit [Fintype V] in
lemma price (A B : Finset V) (e : V × V) : w A B e ≤ mult A B e/30 := by
  obtain ⟨hp,hu⟩ := MultiplicityP50.range A B e
  have ht : mult A B e/32 < 1 := by linarith
  refine sub_le_iff_le_add.mpr ((exp_bound_div_one_sub_of_interval (by positivity) ht).trans ?_)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma sum (A B : Finset V) : ∑ e ∈ keys (A ∪ B), w A B e ≤ (A.card:ℝ)*B.card/30 := by
  refine (sum_le_sum fun e _ => price A B e).trans ?_
  rw [← sum_div,MultiplicityP50.total (EdgesT50.subset _),edges]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have he : ∀ y : V, CutsC50.count (graphOf (keys (A ∪ B))) A y ≤ A.card :=
    fun _ => Nat.cast_le.mpr (card_le_card inter_subset_right)
  exact (sum_le_sum fun y _ => he y).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

lemma moment (G : Network V) (A B : Finset V) :
    tilt (keys (A ∪ B)) (w A B) G = exp (edges G A B/32) := by
  have he : ∑ e ∈ keys (A ∪ B) ∩ encode G, mult A B e = edges G A B := by
    rw [sum_subset inter_subset_right (fun e he hn => MultiplicityP50.inside A B (encode_sub G he)
      (fun h => hn (mem_inter.mpr ⟨h,he⟩))),MultiplicityP50.total (encode_sub G),decode]
  simp only [tilt,w,show ∀ a : ℝ, 1+(a-1) = a by intro a; ring,
    ← exp_sum,← sum_div,he]

end TiltX50
#print axioms TiltX50.sum
#print axioms TiltX50.moment
