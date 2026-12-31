module
public import FansBA50

@[expose] public section

/-! A vertex of remaining degree at most one tenth of the original palette admits four low-cost candidates. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace LateBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open HypBA50 PlanBA50 FansBA50

def low (G : Network V) (W : Finset V) (x : V) (q : ℕ) :=
  ((G.nb x ∩ W).card:ℝ) ≤ (q:ℝ)/10
def remain (G : Network V) (q : ℕ) (W : Finset V) :=
  W.filter fun x => ¬low G W x q

variable (P : Problem G S σ B L d ℓ)
include P

lemma enough (h : low G W x (Fintype.card C)) :
    threshold ℓ ≤ (legal G W σ B x \ frequent G σ x ℓ).card := by
  have h₁ : (B.card:ℝ) ≤ (legal G W σ B x).card + ((G.nb x ∩ W).card:ℝ) :=
    by exact_mod_cast PartialZ50.card G W σ B x
  have h₂ : ((legal G W σ B x).card:ℝ) ≤
      (legal G W σ B x \ frequent G σ x ℓ).card + ((frequent G σ x ℓ).card:ℝ) :=
    by exact_mod_cast (card_le_card_sdiff_add_card (s:=legal G W σ B x) (t:=frequent G σ x ℓ))
  unfold low at h
  apply (Nat.cast_le (α:=ℝ)).mp
  linarith only [h,h₁,h₂,P.palette,P.range.large,P.range.data.hℓ,few P x,sub_card P.range]

lemma candidates (hx : x ∈ S) (h : low G W x (Fintype.card C)) :
    ∃ A, usable G σ L x (400*ℓ) A ∧ ∀ y ∈ fan G σ x A, y ∉ W := by
  have hh := P.candidate hx (sdiff_subset.trans sdiff_subset) (enough P h)
  obtain ⟨A,_,hs,ha⟩ := exists_subsuperset_card_eq (empty_subset _)
    (by simp : (∅ : Finset C).card ≤ 4) hh
  refine ⟨A,⟨hs.trans inter_subset_right,ha.ge,?_⟩,EarlyBA50.avoids
    (hs.trans (inter_subset_left.trans sdiff_subset))⟩
  exact four ha fun i hi => (mem_sdiff.mp (mem_inter.mp (hs hi)).1).2

lemma round (hs : W ⊆ S) :
    PlanBA50.step G σ L W (remain G (Fintype.card C) W) (400*ℓ) := by
  refine ⟨filter_subset _ _,?_⟩
  intro x hx
  obtain ⟨hw,hn⟩ := mem_sdiff.mp hx
  exact candidates P (hs hw) (of_not_not fun h => hn (mem_filter.mpr ⟨hw,h⟩))

end LateBA50
#print axioms LateBA50.round
