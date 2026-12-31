module
public import PatternY50

@[expose] public section

/-! Every simple graph is represented by one subset of the
canonical oriented pairs. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace GraphY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open EdgesT50

abbrev Links (V : Type*) := Finset (V × V)

def all (V : Type*) [Fintype V] : Links V := keys univ

def graphOf (D : Links V) : Network V := graph (fun e => decide (e ∈ D))

def encode (G : Network V) : Links V :=
  (all V).filter fun e => e.2 ∈ G.nb e.1

variable {D : Links V}

lemma mem : key a b ∈ all V ↔ a ≠ b := by simp [all,EdgesT50.mem]

lemma ends {e : V × V} (h : e ∈ all V) : e = key e.1 e.2 ∧ e.1 ≠ e.2 := by
  obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp h
  have hn : x ≠ y := (mem_filter.mp he).2
  change key x y = key (key x y).1 (key x y).2 ∧ (key x y).1 ≠ (key x y).2
  rcases form x y with h|h
  · simp [h,hn]
  · simp [h,hn.symm,← EdgesT50.sym x y]

lemma edgeOf : b ∈ (graphOf D).nb a ↔ b ≠ a ∧ key a b ∈ D := by
  simp [graphOf,edge]

lemma edge_valid (h : D ⊆ all V) : b ∈ (graphOf D).nb a ↔ key a b ∈ D := by
  rw [edgeOf]
  exact ⟨fun e => e.2,fun e => ⟨(mem.mp (h e)).symm,e⟩⟩

omit [Fintype V] in
lemma ext {G H : Network V} (h : ∀ y, G.nb y = H.nb y) : G = H := by
  cases G; cases H
  simp only [Network.mk.injEq]
  exact funext h

lemma encode_sub (G : Network V) : encode G ⊆ all V := filter_subset _ _

lemma decode (G : Network V) : graphOf (encode G) = G := by
  refine ext fun a => ?_
  ext b
  rw [edge_valid (encode_sub G),encode,mem_filter,mem]
  have he : (key a b).2 ∈ G.nb (key a b).1 ↔ b ∈ G.nb a := by
    rcases form a b with h|h
    · rw [h]
    · rw [h]; exact G.sym b a
  rw [he]
  exact ⟨fun h => h.2,fun h => ⟨fun e => G.loopless b (e ▸ h),h⟩⟩

lemma recover (h : D ⊆ all V) : encode (graphOf D) = D := by
  ext e
  rw [encode,mem_filter,edge_valid h]
  constructor
  · rintro ⟨he,ha⟩
    rwa [← (ends he).1] at ha
  intro he
  exact ⟨h he,by rwa [← (ends (h he)).1]⟩

end GraphY50
#print axioms GraphY50.decode
#print axioms GraphY50.recover
