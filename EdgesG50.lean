module
public import MarkedG50

@[expose] public section

/-! Joint inclusion of the edges of a small witness. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace EdgesG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

def scale (m d : ℕ) := ((m:ℝ)+1)^2*(4*d)
def term (n d m k t : ℕ) := ((m:ℝ)+1)*(scale m d/n)^(k+t)

lemma keys_size (ha : A.card ≤ m+1) :
    ((keys A).card:ℝ) ≤ ((m:ℝ)+1)^2 := by
  have he : (keys A).card ≤ (m+1)^2 := by
    rw [pow_two]
    have hu := InternalZ50.size A
    have hv := Nat.mul_le_mul ha ((Nat.sub_le A.card 1).trans ha)
    omega
  exact_mod_cast he

lemma single (ha : A.card ≤ m+1) (hd : 0 < d) (hn : 8*(d+1) ≤ Fintype.card V)
    (hf : 4*(k+t) ≤ Fintype.card V*d) :
    A.card * uniform d (HitI50.many (keys A) (k+t)) ≤ term (Fintype.card V) d m k t := by
  have h₁ : ((keys A).card.choose (k+t):ℝ) ≤ (((m:ℝ)+1)^2)^(k+t) := by
    exact_mod_cast Nat.choose_le_pow _ _ |>.trans
      (Nat.pow_le_pow_left (show (keys A).card ≤ (m+1)^2 by exact_mod_cast keys_size ha) _)
  have h₂ : uniform d (HitI50.many (keys A) (k+t)) ≤
      (scale m d/Fintype.card V)^(k+t) := by
    refine (HitI50.tail _ hd hn hf).trans ?_
    refine le_trans (mul_le_mul_of_nonneg_right h₁ (by positivity :
      0 ≤ (4*(d:ℝ)/Fintype.card V)^(k+t))) ?_
    rw [← mul_pow,scale,← mul_div_assoc]
  unfold term
  exact mul_le_mul (by exact_mod_cast ha) h₂
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)

end EdgesG50
#print axioms EdgesG50.single
