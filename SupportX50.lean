module
public import StepX50

@[expose] public section

/-! A potential edge set on a small vertex set has the sharper joint inclusion estimate without a restriction on its cardinality. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50 ExtraI50
namespace SupportX50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D F : Links V}
  {x y : V} {d n m : ℕ} {ℓ p a b u t : ℝ}
open StepX50

lemma ends_in {e : V × V} (h : e ∈ keys A) : e.1 ∈ A ∧ e.2 ∈ A := by
  obtain ⟨⟨u,v⟩,he,rfl⟩ := mem_image.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp he).1
  change (key u v).1 ∈ A ∧ (key u v).2 ∈ A
  rcases form u v with h|h <;> rw [h] <;> exact ⟨by assumption,by assumption⟩

lemma cardinal (hr : ∀ x, (G.nb x).card = d) (hs : F ⊆ keys A) (hf : contains F G) :
    F.card ≤ A.card*d := by
  have hu : F ⊆ A.biUnion (fun x => (G.nb x).image (fun y => (x,y))) := by
    rintro ⟨x,y⟩ he
    exact mem_biUnion.mpr ⟨x,(ends_in (hs he)).1,mem_image.mpr ⟨y,(mem_filter.mp (hf he)).2,rfl⟩⟩
  refine (card_le_card hu).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun i _ => card_image_le.trans (hr i).le).trans_eq ?_
  rw [sum_const,smul_eq_mul]

theorem bound (H : Data (Fintype.card V) d ℓ)
    (ha : 64*A.card ≤ Fintype.card V) (hs : F ⊆ keys A) :
    uniform d (contains F) ≤ density (Fintype.card V) d ^ F.card := by
  by_cases he : ((ensemble V d).filter (contains F)).Nonempty
  · obtain ⟨G,hG⟩ := he
    obtain ⟨hg,hf⟩ := mem_filter.mp hG
    have ht := cardinal (EnsembleY50.mem.mp hg) hs hf
    have hu := Nat.mul_le_mul_right d ha
    rw [mul_assoc] at hu
    exact power H (by omega) (hs.trans (EdgesT50.subset A))
  rw [uniform,not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_div]
  unfold density
  positivity

end SupportX50
#print axioms SupportX50.bound
