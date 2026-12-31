module
public import PartitionZ50

@[expose] public section

/-! No-edge events and cuts between disjoint sets. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50
namespace AvoidZ50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D : Links V} {G : Network V}
  {T A B : Finset V} {a b x y z w v : V} {d n : ℕ}

open ExchangeZ50 CompareZ50 DampZ50

def lonely (A B : Finset V) (G : Network V) :=
  ∀ x ∈ A, ∀ y ∈ B, y ∉ G.nb x

def cross (A B : Finset V) :=
  (A ×ˢ B).image (fun e => key e.1 e.2)

theorem avoid {F : Links V} (hF : F ⊆ keys T)
    (hn : 0 < Fintype.card V) (hd : 0 < d) (Q : Network V → Prop)
    (h : ∀ D ∈ regular V d, Q (graphOf D) → Disjoint F D) :
    EnsembleY50.uniform d Q ≤ exp (-rate (Fintype.card V) d T.card * F.card) := by
  let f := fun e => if e ∈ F then (0:ℝ) else 1
  have hf : supported T f := by
    refine ⟨fun e => ?_,fun e he => ite_eq_right (fun hu => he (hF hu))⟩
    unfold f
    split <;> norm_num
  have ht : ∑ e ∈ F, (1-f e) = F.card := by
    refine (sum_congr (g:=fun _ => (1:ℝ)) rfl ?_).trans (by simp)
    exact fun e he => by simp [f,he]
  refine le_trans (PartitionZ50.tail hf hF hn hd Q (u:=0) ?_) ?_
  · intro D hD hq
    have hu : weight (mask F f) D = 1 :=
      prod_eq_one (fun e he => ite_eq_right (fun hm => disjoint_left.mp (h D hD hq) hm he))
    simp [hu]
  rw [ht,zero_sub,neg_mul]

lemma cross_size (h : Disjoint A B) : (cross A B).card = A.card*B.card := by
  unfold cross
  rw [card_image_iff.mpr _,card_product]
  rintro ⟨a,b⟩ he ⟨x,y⟩ hf h'
  obtain ⟨ha,hb⟩ := mem_product.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp hf
  rcases same_key.mp h' with ⟨ha',hb'⟩|⟨ha',hb'⟩
  · exact Prod.ext ha' hb'
  exact (disjoint_left.mp h ha (ha' ▸ hy)).elim

theorem disjoint (h : Disjoint A B) (hn : 0 < Fintype.card V) (hd : 0 < d) :
    EnsembleY50.uniform d (lonely A B) ≤
      exp (-rate (Fintype.card V) d (A.card+B.card) * (A.card*B.card)) := by
  have hs : cross A B ⊆ keys (A ∪ B) := by
    intro e he
    obtain ⟨⟨x,y⟩,hi,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp hi
    exact EdgesT50.mem.mpr ⟨mem_union_left _ hx,mem_union_right _ hy,
      fun het => disjoint_left.mp h hx (het ▸ hy)⟩
  refine le_trans (avoid hs hn hd _ ?_) ?_
  · intro D hD he
    apply disjoint_left.mpr
    intro e hm ht
    obtain ⟨⟨x,y⟩,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨hx,hy⟩ := mem_product.mp hi
    exact he x hx y hy ((edge_valid (SliceY50.mem.mp hD).1).mpr ht)
  rw [cross_size h,card_union_of_disjoint h,Nat.cast_mul]

end AvoidZ50
#print axioms AvoidZ50.avoid
#print axioms AvoidZ50.disjoint
