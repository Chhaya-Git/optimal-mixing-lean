module
public import ScalarBO50

@[expose] public section

/-! A one-sided Bernstein estimate for any prescribed finite labelled test on a regular graph. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 PaperB
namespace TailBO50
set_option maxHeartbeats 1900000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p : I → ℝ} {f g : V → ℝ} {X T : Finset V}
    {n d m k h s : ℕ} {ℓ r x y u B z : ℝ}

open TiltBO50 FormBO50 ScalarBO50 EnsembleY50 ScopeH50

def excess (f g : V → ℝ) (ℓ r B S : ℝ) (G : Network V) :=
  cost ℓ r B (mass f) (energy g) S < form G r f g

theorem bound (a b : I → ℝ) (g : V → I) (S : ℝ) (hb : 0 < B)
    (H : Data (Fintype.card V) d ℓ) (h : Fintype.card V*d=2*m)
    (ha : ∀ i, |a i| ≤ 1) (hu : ∀ i, |b i| ≤ B) :
    uniform d (excess (a ∘ g) (b ∘ g) ℓ (d/(Fintype.card V:ℝ)) B S) ≤
      exp (4*(d:ℝ)^2+budget I m-128*ℓ*S) := by
  have hd := Nat.cast_pos.mp H.hd
  have hn := Nat.cast_pos.mp H.hn
  have hm : 0 < m := by have := Nat.mul_pos hn hd;omega
  have hs := TinyM50.order H
  apply le_of_mul_le_mul_left _ (exp_pos (-4*(d:ℝ)^2))
  refine (SimpleBM50.conditioning hd h (by omega) _).trans ?_
  let L := level ℓ (d/(Fintype.card V:ℝ)) B S (a ∘ g) (b ∘ g)
  refine (TargetBN50.mono ?_).trans ((SwapBO50.transfer a b g h hm L
    (by positivity : 0 ≤ 1/(4*B))).trans ?_)
  · rintro e ⟨hs,he⟩
    rw [excess,score_eq _ hs] at he
    exact (lt_sub_iff_add_lt.mp he)
  refine (mul_le_mul_of_nonneg_left (evaluate a b g ℓ S hb h hn ha hu)
    (exp_pos (budget I m)).le).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

end TailBO50
#print axioms TailBO50.bound
