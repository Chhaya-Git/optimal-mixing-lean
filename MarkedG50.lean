module
public import CommonG50

@[expose] public section

/-! Charge a witness to its vertices and sum over all possible vertex sets of a given size. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace MarkedG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

def found (k t : ℕ) (g : V) (G : Network V) :=
  ∃ A : Finset V, g ∈ A ∧ A.card = k+1 ∧ 2*(k+t) ≤ G.incid A

def marked (k t : ℕ) (g : V) (A : Finset V) (G : Network V) :=
  g ∈ A ∧ HitI50.many (keys A) (k+t) G

lemma sum (A : Finset V) (d k t : ℕ) :
    (∑ g, uniform d (marked k t g A)) =
      A.card * uniform d (HitI50.many (keys A) (k+t)) := by
  have ht : ∀ g, uniform d (marked k t g A) =
      if g ∈ A then uniform d (HitI50.many (keys A) (k+t)) else 0 := by
    intro g
    by_cases h : g ∈ A
    · have he : marked k t g A = HitI50.many (keys A) (k+t) := by funext G; simp [marked,h]
      rw [he,ite_eq_left h]
    simp [uniform,marked,h]
  simp only [ht,Fintype.sum_ite_mem,sum_const,nsmul_eq_mul]

lemma event (g : V) (d k t : ℕ) :
    uniform d (found k t g) ≤
      ∑ A ∈ (univ:Finset V).powersetCard (k+1), uniform d (marked k t g A) := by
  refine UnionH50.union d _ _ ?_
  rintro G ⟨A,hg,ha,ht⟩
  rw [InsideI50.incid] at ht
  exact ⟨A,mem_powersetCard.mpr ⟨subset_univ _,ha⟩,hg,
    show k+t ≤ (encode G ∩ keys A).card by omega⟩

lemma total (V : Type*) [Fintype V] (d k t : ℕ) :
    (∑ g : V, uniform d (found k t g)) ≤
      ∑ A ∈ (univ:Finset V).powersetCard (k+1),
        A.card * uniform d (HitI50.many (keys A) (k+t)) := by
  refine le_trans (sum_le_sum fun g _ => event g d k t) ?_
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun A _ => sum A d k t)

end MarkedG50
#print axioms MarkedG50.total
