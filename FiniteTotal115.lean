module
public import Aggregate115
public import PairHistogram115
public import JointBox115
public import Decay115

@[expose] public section

/-! Upper bound for decorated assignments on a random pairing.
Each feasible histogram has the entropy of the decorated vertices
minus half the degree times the entropy of directed port labels. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {V J A : Type} [Fintype V] [Nonempty V] [Fintype J] [Fintype A] {d q : ℕ}

def rev115 (f : V → A × (Fin d → A)) :=
  ∀ a b, emp115 (ports115 f) (a,b) = emp115 (ports115 f) (b,a)

def exponent115 (f : V → A × (Fin d → A)) :=
  entropy (emp115 f) - (d:ℝ)/2 * entropy (emp115 (ports115 f))

def penalty115 (a d n : ℕ) := loss115 (a*a^d) (a*a) d n

omit [Fintype A] [Nonempty V] in
theorem shuffle_rev115 (e : J × Bool ≃ V × Fin d) (f : V → A × (Fin d → A))
    (h : 0 < shuffle115 (ports115 f) (opp115 e Prod.swap)) : rev115 f :=
  fun a b => (shuffle_reversal115 e (R:=Prod.swap) (fun _ => rfl) (ports115 f)
    h (a,b)).symm

theorem histogram_total115 (e : J × Bool ≃ V × Fin d)
    (s : Finset (V → A × (Fin d → A))) (hd : 0 < d) {C : ℝ}
    (h : ∀ f ∈ s, rev115 f → exponent115 f ≤ C) :
    (∑ f ∈ s, shuffle115 (ports115 f) (opp115 e Prod.swap)) ≤
      penalty115 (Fintype.card A) d (Fintype.card V) * exp ((Fintype.card V:ℝ)*C) := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  unfold penalty115 loss115
  rw [mul_assoc]
  have ha : Fintype.card (A × (Fin d → A)) = Fintype.card A * Fintype.card A ^ d := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [←ha]
  apply aggregate115 s _ (by positivity)
  intro f hf
  by_cases hp : 0 < shuffle115 (ports115 f) (opp115 e Prod.swap)
  · have hr := h f hf (shuffle_rev115 e f hp)
    unfold exponent115 at hr
    have hu := shuffle_bound115 e (R:=Prod.swap) (fun _ => rfl) (ports115 f)
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hu
    refine hu.trans ?_
    rw [mul_assoc,←exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  exact (le_of_not_gt hp).trans (by positivity)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.shuffle_rev115
#print axioms PaperB.Overlap107.histogram_total115
