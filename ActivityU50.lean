module
public import ChargeU50

@[expose] public section

/-! Common neighbours contribute oriented surplus edges. This bounds the summed activities on the intersection. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Local56
namespace LocalU50
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] [Fintype C]
  {x y v z : V} {G A : Network V} {L : V → Finset C} {ℓ K : ℝ}
open Shape45 (extra mem_ball_child)

omit [Fintype V] in
theorem common (h : y ∈ G.nb x) :
    (G.nb y ∩ G.nb x).card ≤ (extra G x).card := by
  let c := G.nb y ∩ G.nb x
  have hs : c.image (fun v => (y,v)) ⊆ extra G x := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_ball_child G h,mem_ball_child G hb⟩,ha,
      fun hu => hu.elim (fun k => k.2.1 hb) (fun k => k.2.1 h)⟩
  have ht := card_le_card hs
  rwa [card_image_of_injective _ (fun _ _ he => congrArg Prod.snd he)] at ht

omit [Fintype V] in
theorem mass {l : V → ℝ} (hl : ∀ v, l v ≤ 1/4)
    (hh : (G.nb y ∩ G.nb x).card ≤ 2) :
    ∑ r ∈ G.nb y ∩ ball G x, l r ≤ 1 := by
  have hs : G.nb y ∩ ball G x ⊆ insert x (G.nb y ∩ G.nb x) := by
    intro z hz
    obtain ⟨hy,hx⟩ := mem_inter.mp hz
    exact mem_insert.mpr ((mem_insert.mp hx).imp_right fun k => mem_inter.mpr ⟨hy,k⟩)
  have ht := (card_le_card hs).trans (card_insert_le _ _)
  have hu : ((G.nb y ∩ ball G x).card : ℝ) ≤ 3 :=
    by exact_mod_cast (show (G.nb y ∩ ball G x).card ≤ 3 by omega)
  refine (sum_le_sum (s:=G.nb y ∩ ball G x) fun r _ => hl r).trans ?_
  rw [sum_const,nsmul_eq_mul]
  linarith

theorem activity (H : Frame45.Frame G L ℓ K) {l : V → ℝ} (hl : ∀ v, l v ≤ 1/4) :
    ∀ x, ∀ y ∈ D G x, ∑ r ∈ G.nb y ∩ ball G x, l r ≤ 1 :=
  fun x _ h => mass hl ((common (sub G x h)).trans (surplus H x))

theorem activity_sub (H : GeometryG50.simple A) (hs : ∀ x, G.nb x ⊆ A.nb x)
    {l : V → ℝ} (hl : ∀ v, l v ≤ 1/4) :
    ∀ x, ∀ y ∈ D G x, ∑ r ∈ G.nb y ∩ ball G x, l r ≤ 1 := by
  intro x y h
  refine mass hl ((card_le_card (inter_subset_inter (hs y) (hs x))).trans (H.2 y x ?_))
  rintro rfl
  exact G.loopless _ (sub G _ h)

end LocalU50
#print axioms LocalU50.activity
#print axioms LocalU50.activity_sub
