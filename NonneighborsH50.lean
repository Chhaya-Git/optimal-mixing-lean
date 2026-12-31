module
public import AvoidH50

@[expose] public section

/-! Pay for witnessing pairs by the exponential moment of their
cardinalities under counting measure. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 EnsembleY50 AvoidZ50
namespace NonneighborsH50
set_option maxHeartbeats 1700000
variable {V I : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n q m : ℕ} {ℓ p r u t x y W T R K : ℝ}

open ScopeH50 AvoidH50
variable {a F c : ℝ}

variable (D : Data (Fintype.card V) d ℓ) (P : Params (Fintype.card V) d ℓ a t F c)
include D P

lemma pair (h : test A B a (F*size (Fintype.card V) d ℓ)) :
    uniform d (lonely A B) ≤ exp ((3-c*F)*size (Fintype.card V) d ℓ -
      ℓ*A.card - (t-2-c)*B.card) := by
  obtain ⟨hd,⟨ha,ha'⟩,hb,hb'⟩ := h
  refine (AvoidZ50.disjoint hd (Nat.cast_pos.mp D.hn) (Nat.cast_pos.mp D.hd)).trans
    (exp_le_exp.mpr ?_)
  have hu : ((A.card+B.card:ℕ):ℝ) ≤ ℓ*size (Fintype.card V) d ℓ := by
    rw [Nat.cast_add]
    exact (add_le_add ha' hb').trans (volume D P)
  have ht := mul_le_mul_of_nonneg_right (low D P ha hu) (Nat.cast_nonneg (α:=ℝ) B.card)
  have he : ℓ*A.card ≤ 3*size (Fintype.card V) d ℓ := by
    unfold size
    linarith only [mul_le_mul_of_nonneg_left (ha'.trans (add_le_add_left P.upper _)) D.hℓ.le,
      mul_le_mul_of_nonneg_left D.scale_one D.hℓ.le]
  linarith only [ht,he,mul_le_mul_of_nonneg_left hb P.charge]

theorem estimate :
    uniform d (fun G : Network V => ¬Good G a (F*size (Fintype.card V) d ℓ)) ≤
      exp (-size (Fintype.card V) d ℓ) := by
  have hp : 0 ≤ size (Fintype.card V) d ℓ := by linarith [D.size_one]
  refine (WitnessH50.pair (f:=lonely) (P:=fun A B => test A B a (F*size (Fintype.card V) d ℓ))
    (fun _ => witness P.nonneg (mul_nonneg P.positive.le hp))
    (fun _ _ => pair D P)).trans (exp_le_exp.mpr ?_)
  linarith only [D.price,P.entropy,mul_le_mul_of_nonneg_right P.gap hp]

end NonneighborsH50
#print axioms NonneighborsH50.estimate
