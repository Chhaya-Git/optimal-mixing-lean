module
public import GraphBM50

@[expose] public section

/-! Render a graph as an ordered sequence of edges, each given one of its two orientations. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 HistBE50 EdgesT50 GraphY50 PaperB EdgeBL50 PrefixBL50 EnsembleY50
namespace OrderBM50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {n d m : ℕ}
    {G : Network V} {w : Slots m → V} {i j k : Fin m} {S : Finset (Fin m)}
    {x y z a b u v : V} {s t : Slots m}

open GraphBM50

abbrev Records (G : Network V) (m : ℕ) :=
  (Fin m ≃ ↥(encode G)) × (Fin m → Bool)

def render (r : Records G m) (t : Slots m) :=
  if t.2 = r.2 t.1 then (r.1 t.1).val.1 else (r.1 t.1).val.2

lemma read (r : Records G m) (j : Fin m) : link (render r) j = (r.1 j).val := by
  have he := (GraphY50.ends (encode_sub G (r.1 j).2)).1
  cases h : r.2 j
  · simpa [link,render,h] using he.symm
  simp [link,render,h,← EdgesT50.sym (r.1 j).val.1 (r.1 j).val.2,← he]

lemma valid (r : Records G m) : Simple (render r) univ := by
  constructor
  · intro j _
    exact GraphY50.mem.mp (show link (render r) j ∈ GraphY50.all V by
      rw [read];exact encode_sub G (r.1 j).2)
  intro i _ j _ he
  rw [read,read] at he
  exact r.1.injective (Subtype.ext he)

lemma writes (r : Records G m) : network (render r) = G := by
  have hc : code (render r) = encode G := by
    ext e
    constructor
    · intro he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      rw [read]
      exact (r.1 j).2
    intro he
    obtain ⟨j,hj⟩ := r.1.surjective ⟨e,he⟩
    exact mem_image.mpr ⟨j,mem_univ _,(read _ _).trans (congrArg Subtype.val hj)⟩
  rw [network,hc,decode]

lemma injective : Function.Injective (render (G:=G) (m:=m)) := by
  intro r s h
  have he : r.1 = s.1 := by
    refine Equiv.ext fun j => Subtype.ext ?_
    rw [← read,← read,h]
  refine Prod.ext he (funext fun j => ?_)
  have ht := congrFun h (j,false)
  have hd := (GraphY50.ends (encode_sub G (s.1 j).2)).2
  cases a : r.2 j <;> cases b : s.2 j <;>
    simp [render,a,b,he,hd,hd.symm] at ht ⊢

end OrderBM50
#print axioms OrderBM50.injective
