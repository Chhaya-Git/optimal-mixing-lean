module
public import NearH50

@[expose] public section

/-! The three independent-set estimates hold simultaneously
except for an exponentially small fraction of regular graphs. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 EnsembleY50 AvoidZ50
namespace CoverH50
set_option maxHeartbeats 1700000
variable {V I : Type*} [Fintype V] {G : Network V} {A B : Finset V}
  {d n q m : ℕ} {ℓ p r u t x y W T R K : ℝ}

open ScopeH50 BandH50 AvoidH50

def far (G : Network V) (q d : ℕ) (ℓ R W : ℝ) :=
  Good G ((1+W)*avg (Fintype.card V) q) (1/(1024*R)*size (Fintype.card V) d ℓ)

def near (G : Network V) (q d : ℕ) (ℓ W T : ℝ) :=
  Good G ((1-3*W)*avg (Fintype.card V) q) (T/4096*size (Fintype.card V) d ℓ)

def all (G : Network V) (q : ℕ) (ℓ R W T : ℝ) :=
  ObserveU50.Classes G ℓ ∧ CoverB50.cover G q R ℓ W T

variable (D : Band (Fintype.card V) d q ℓ K R W T)
include D

lemma cover (hf : far G q d ℓ R W) (hn : near G q d ℓ W T) :
    CoverB50.cover G q R ℓ W T := by
  intro A _
  constructor
  · exact fun h => le_trans (mul_le_mul_of_nonneg_right (hf _ h)
      (div_nonneg D.hR.le D.data.hℓ.le)) (FarH50.bound D)
  exact fun h => le_trans (mul_le_mul_of_nonneg_right (hn _ h)
    (div_nonneg zero_le_one (mul_nonneg D.hT.le D.data.hℓ.le))) (NearH50.bound D)

theorem probability :
    uniform d (fun G : Network V => ¬all G q ℓ R W T) ≤
      3 * exp (-size (Fintype.card V) d ℓ) := by
  have hf : uniform d (fun G : Network V => ¬far G q d ℓ R W) ≤
      exp (-size (Fintype.card V) d ℓ) := NonneighborsH50.estimate D.data (FarH50.params D)
  have hn : uniform d (fun G : Network V => ¬near G q d ℓ W T) ≤
      exp (-size (Fintype.card V) d ℓ) := NonneighborsH50.estimate D.data (NearH50.params D)
  have h := UnionH50.two (Q:=fun G : Network V => ¬CoverB50.cover G q R ℓ W T)
    (A:=fun G => ¬far G q d ℓ R W) (B:=fun G => ¬near G q d ℓ W T)
    d (fun G h => by by_cases he : far G q d ℓ R W; exact Or.inr (fun ht => h (cover D he ht)); exact Or.inl he)
  refine (UnionH50.two (A:=fun G => ¬ObserveU50.Classes G ℓ)
    (B:=fun G => ¬CoverB50.cover G q R ℓ W T) d (fun _ => not_and_or.mp)).trans ?_
  linarith only [hf,hn,h,ClassesH50.classes D.data]

end CoverH50
#print axioms CoverH50.cover
#print axioms CoverH50.probability
