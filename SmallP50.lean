module
public import PenaltyP50

@[expose] public section

/-! For supports of size at most n/64 the rate is at least 15d/(16n). -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50
namespace SmallP50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D : Links V}
  {d n m : ℕ} {ℓ p a b u t : ℝ}

def low (A B : Finset V) (d : ℕ) (ℓ : ℝ) (G : Network V) :=
  edges G A B < 3/4*((d:ℝ)/Fintype.card V)*A.card*B.card - 1024*ℓ*(A.card+(B.card:ℝ))

lemma rate (H : Data n d ℓ) (h : 64*(m:ℝ) ≤ n) :
    15/16*((d:ℝ)/n) ≤ ExchangeZ50.rate n d m := by
  rw [show (15:ℝ)/16 = 1-1/16 by norm_num]
  refine RateZ50.lower (Nat.cast_pos.mp H.hn) (Nat.cast_pos.mp H.hd) ?_ (by norm_num)
  have hd := H.hd
  have hn := H.hn
  have hu : 1000 ≤ (d:ℝ) := H.hl.trans H.high
  field_simp
  linarith only [H.graph,H.order,mul_le_mul_of_nonneg_left hu hn.le,
    mul_le_mul_of_nonneg_right h hd.le]

lemma arithmetic (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 1000 ≤ ℓ) (hu : 15/16*((a*b-b)/32) ≤ u) (hu' : 0 ≤ u)
    (ht : 15/16*p ≤ t) :
    (3/4*p*a*b - 1024*ℓ*(a+b))/32 + -t*u ≤ -20*ℓ*(a+b) := by
  linarith only [mul_le_mul_of_nonneg_right ht hu',mul_le_mul_of_nonneg_left hu hp,
    mul_le_mul_of_nonneg_right hl ha,mul_le_mul_of_nonneg_right hl hb,
    mul_le_mul_of_nonneg_right hp' hb,show 0 ≤ p*a*b by positivity,ha,hb]

end SmallP50
#print axioms SmallP50.rate
#print axioms SmallP50.arithmetic
