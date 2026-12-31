module
public import FormBO50

@[expose] public section

/-! Cancellation of the variance and centring terms for the common tilt. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 PaperB
namespace ScalarBO50
set_option maxHeartbeats 1900000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p : I → ℝ} {f g : V → ℝ} {X T : Finset V}
    {n d m k h s : ℕ} {ℓ r x y u B z : ℝ}

open TiltBO50 FormBO50

def cost (ℓ r B A V S : ℝ) := 512*B*ℓ*S + r/B*A*V

def level (ℓ r B S : ℝ) (f g : V → ℝ) :=
  cost ℓ r B (mass f) (energy g) S + r*(∑ i, f i)*(∑ j, g j)

lemma cancel (n m r z B A V S x y ℓ : ℝ)
    (hn : 0 < n) (hz : z=1/(4*B)) (hb : 0 < B) (hm : r*n^2=2*m) :
    m*(2*z*(x/n)*(y/n)+8*z^2*(A/n)*(V/n)) -
      z*(cost ℓ r B A V S + r*x*y) = -(128*ℓ*S) := by
  have ht : m=r*n^2/2 := by linarith
  rw [ht,hz,cost]
  field_simp
  ring

lemma evaluate (a b : I → ℝ) (g : V → I) (ℓ S : ℝ) (hb : 0 < B)
    (h : Fintype.card V*d=2*m) (hn : 0 < Fintype.card V)
    (ha : ∀ i, |a i| ≤ 1) (hu : ∀ i, |b i| ≤ B) :
    mgf (ModeBE50.empirical (HistBE50.freq g) (Fintype.card V)) a b (1/(4*B))^m /
      exp (1/(4*B)*level ℓ (d/(Fintype.card V:ℝ)) B S (a ∘ g) (b ∘ g)) ≤
        exp (-(128*ℓ*S)) := by
  have hp := ModeBE50.law (HistBE50.total g) hn
  have he := TiltBO50.exponential hp ha hu (by positivity : 0 ≤ 1/(4*B)) (by field_simp; exact le_rfl)
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (TiltBO50.nonnegative hp _ _ _) he m) (exp_pos _).le).trans_eq ?_
  rw [← exp_nat_mul,← exp_sub,average,average,average,average]
  congr 1
  have hh : (d:ℝ)/Fintype.card V * (Fintype.card V:ℝ)^2 = 2*m := by
    have he : (Fintype.card V:ℝ)*d=2*m := by exact_mod_cast h
    rw [← he]
    field_simp
  exact cancel _ _ _ _ B (mass (a ∘ g)) (energy (b ∘ g)) S (∑ i, a (g i))
    (∑ i, b (g i)) ℓ (by positivity) rfl hb hh

end ScalarBO50
#print axioms ScalarBO50.evaluate
