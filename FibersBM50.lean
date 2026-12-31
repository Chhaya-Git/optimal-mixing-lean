module
public import OrderBM50

@[expose] public section

/-! Each simple regular graph has the same number of endpoint words. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 HistBE50 EdgesT50 GraphY50 PaperB EdgeBL50 PrefixBL50 EnsembleY50
namespace FibersBM50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {n d m : ℕ}
    {G : Network V} {w : Slots m → V} {i j k : Fin m} {S : Finset (Fin m)}
    {x y z a b u v : V} {s t : Slots m}

open OrderBM50 GraphBM50

lemma inverse (hs : Simple w univ) (hg : network w = G) :
    ∃ r : Records G m, render r = w := by
  have he : code w = encode G := by
    rw [← hg,network,recover (EdgeBL50.subset hs)]
  let f : Fin m → ↥(encode G) := fun i =>
    ⟨link w i,he ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun i j h => hs.2 (mem_univ _) (mem_univ _) (congrArg Subtype.val h)
    intro e
    have ht : e.1 ∈ code w := he.symm ▸ e.2
    obtain ⟨i,_,hi⟩ := mem_image.mp ht
    exact ⟨i,Subtype.ext hi⟩
  let B : Fin m → Bool := fun i => if w (i,false)=(link w i).1 then false else true
  refine ⟨(Equiv.ofBijective f hf,B),?_⟩
  funext ⟨i,b⟩
  change (if b = B i then (link w i).1 else (link w i).2) = w (i,b)
  have hn := hs.1 i (mem_univ _)
  rcases form (w (i,false)) (w (i,true)) with h|h <;>
    cases b <;> simp [B,link,h,hn]

def copies (m : ℕ) := m.factorial*2^m

lemma records (h : Fintype.card V*d=2*m) (hg : G ∈ ensemble V d) :
    Fintype.card (Records G m) = copies m := by
  have he : Fintype.card (Fin m) = Fintype.card ↥(encode G) := by
    rw [Fintype.card_fin,Fintype.card_coe,GraphBM50.size h hg]
  rw [Fintype.card_prod,Fintype.card_equiv (Fintype.equivOfCardEq he),Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool]
  rfl

theorem fiber (h : Fintype.card V*d=2*m) (hg : G ∈ ensemble V d) :
    ((tested V d (univ : Finset (Fin m))).filter (fun w => network w = G)).card = copies m := by
  have he : (tested V d (univ : Finset (Fin m))).filter (fun w => network w = G) =
      (univ : Finset (Records G m)).image render := by
    ext w
    constructor
    · intro hw
      obtain ⟨hw,hg'⟩ := mem_filter.mp hw
      obtain ⟨r,hr⟩ := inverse (PrefixBL50.mem.mp hw).2 hg'
      exact mem_image.mpr ⟨r,mem_univ _,hr⟩
    intro hr
    obtain ⟨r,_,rfl⟩ := mem_image.mp hr
    refine mem_filter.mpr ⟨PrefixBL50.mem.mpr ⟨?_,valid r⟩,writes r⟩
    funext x
    rw [degree (valid r),writes,EnsembleY50.mem.mp hg]
  rw [he,card_image_of_injective _ OrderBM50.injective,card_univ,records h hg]

end FibersBM50
#print axioms FibersBM50.fiber
