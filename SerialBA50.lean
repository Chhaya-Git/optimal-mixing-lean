module
public import LateBA50

@[expose] public section

/-! Three-degeneracy handles the serial tail and later permits a proper assignment from the four candidates. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50
namespace SerialBA50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ}
open HypBA50 PlanBA50 LateBA50 SparseM50

lemma vertex (H : small 4 (1/(d:ℝ)^3) G)
    (hs : (W.card:ℝ) ≤ Fintype.card V/(d:ℝ)^3) (hw : W.Nonempty) :
    ∃ x ∈ W, (G.nb x ∩ W).card < 4 := by
  have hu := H W (by rw [one_div,← div_eq_mul_inv];exact hs) hw
  by_contra! hf
  have he := sum_le_sum hf
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at he
  exact hu.not_ge he

variable (P : Problem G S σ B L d ℓ)
include P

lemma exists_plan (hs : W ⊆ S) (hc : (W.card:ℝ) ≤ Fintype.card V/(d:ℝ)^3) (X : Finset V) :
    ∃ Y c, Plan G σ L W X Y c (400*ℓ) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases hn : W.Nonempty
    · obtain ⟨x,hx,hv⟩ := vertex P.thin hc hn
      have hu := erase_subset x W
      obtain ⟨Y,c,h⟩ := ih _ (erase_ssubset hx) (hu.trans hs) ((Nat.cast_le.mpr (card_le_card hu)).trans hc)
      have ht : PlanBA50.step G σ L W (W.erase x) (400*ℓ) := by
        refine ⟨hu,?_⟩
        intro y hy
        have he : y = x := by
          by_contra he
          exact (mem_sdiff.mp hy).2 (mem_erase.mpr ⟨he,(mem_sdiff.mp hy).1⟩)
        subst y
        refine candidates P (hs hx) ?_
        have h₁ : ((G.nb x ∩ W).card:ℝ) < 4 := by exact_mod_cast hv
        unfold low
        linarith [P.range.large,P.range.data.hl]
      obtain ⟨g,hg⟩ := LiftBA50.extend ht le_rfl h
      exact ⟨_,g,hg⟩
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,fun _ => ∅,by constructor <;> simp⟩

lemma serial (hs : W ⊆ S) (hc : (W.card:ℝ) ≤ Fintype.card V/(d:ℝ)^3) (X : Finset V) :
    admits G σ L W X (400*ℓ) (W.card+(X.card:ℝ)) := by
  obtain ⟨Y,c,h⟩ := exists_plan P hs hc X
  exact ⟨Y,c,h,add_le_add_left (Nat.cast_le.mpr (card_le_card h.sub)) _⟩

end SerialBA50
#print axioms SerialBA50.serial
