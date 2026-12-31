module
public import Clear97

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real CutsC50
set_option maxHeartbeats 1300000
variable {V C : Type*} {G : Network V} {A : V → Finset C} {s : V → C}
    {blank b : C} {S D : Finset V} {d k : ℕ} {ℓ c : ℝ}

/-- Counting a cut in the other direction gives the same number even
for overlapping sets. -/
theorem flip98 (G : Network V) (U T : Finset V) :
    edges G T U = edges G U T := by
  have one (y : V) (W : Finset V) :
      CutsC50.count G W y = ∑ x ∈ W, if x ∈ G.nb y then (1:ℝ) else 0 := by
    rw [CutsC50.count, ← sum_filter, show W.filter (· ∈ G.nb y) = G.nb y ∩ W by
      ext; simp [and_comm]]
    simp
  simp only [edges, one]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.sym y x]

/-- Each induced edge has at least one endpoint outside the independent set. -/
theorem cover98 [DecidableEq C] (hs : Admissible G blank A s)
    (hlive : ∀ x ∈ S, s x ≠ blank) (U : Finset V) (hu : U ⊆ S) (b : C) :
    (G.incid U:ℝ) ≤ 2*edges G (U \ users S s b) U := by
  let T := U \ users S s b
  have ht : T ⊆ U := sdiff_subset
  have inner (x : V) (hx : x ∈ U \ T) : G.nb x ∩ U ⊆ G.nb x ∩ T := by
    obtain ⟨hxu,hxt⟩ := mem_sdiff.mp hx
    have hb : s x = b := by
      by_contra he
      exact hxt (mem_sdiff.mpr ⟨hxu,fun h => he (mem_filter.mp h).2⟩)
    intro y hy
    obtain ⟨hyx,hyu⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨hyx,mem_sdiff.mpr ⟨hyu,fun h =>
      (hs.proper x (hlive x (hu hxu)) y hyx) ((mem_filter.mp h).2.trans hb.symm)⟩⟩
  have h : edges G U (U \ T) ≤ edges G T U := by
    refine le_trans (b := edges G T (U \ T)) ?_ ?_
    · exact sum_le_sum fun x hx => Nat.cast_le.mpr (card_le_card (inner x hx))
    · exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => Nat.cast_nonneg _
  have heq : (G.incid U:ℝ) = edges G U (U \ T) + edges G U T := by
    rw [edges,edges,sum_sdiff ht, Network.incid,Nat.cast_sum]
    rfl
  change _ ≤ 2*edges G T U
  rw [heq,two_mul]
  exact add_le_add h (flip98 G T U).le

/-- It is sufficient to have a small first set. No size restriction
on the union is needed for this deterministic estimate. -/
theorem crude98 (hr : ∀ x, (G.nb x).card = d) (T U : Finset V) :
    edges G T U ≤ T.card*(d:ℝ) := by
  rw [flip98]
  refine le_trans (b := ∑ _ ∈ T, (d:ℝ)) (sum_le_sum fun x _ =>
    Nat.cast_le.mpr ((card_le_card inter_subset_left).trans_eq (hr x))) ?_
  simp

end PaperB.Clear97
#print axioms PaperB.Clear97.flip98
#print axioms PaperB.Clear97.cover98
#print axioms PaperB.Clear97.crude98
