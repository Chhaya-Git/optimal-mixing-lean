module
public import AllG50

@[expose] public section

/-! Uniform local geometry and the number of exceptional centres. -/
noncomputable section
open scoped Classical
open Finset Real PaperB EdgesT50 GraphY50 DegreeY50 SliceY50 Shape45 EnsembleY50
namespace GeometryG50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {D F : Links V} {G : Network V}
  {T A B : Finset V} {a b g x y z w v : V} {d n k t m : ℕ} {ℓ : ℝ}

open ScopeH50 RootG50 SizeG50 Rare44

def simple (G : Network V) :=
  (∀ g, G.incid (G.nb g) ≤ 2) ∧
  ∀ g x, g ≠ x → (G.nb g ∩ G.nb x).card ≤ 2

def extraAt (G : Network V) (g : V) := 0 < (extra G g).card

def bounded (G : Network V) (t : ℕ) :=
  ∀ g, (edges G g).card ≤ 2*((ball G g).card+t)

def unicyclic (G : Network V) :=
  ∀ g, (edges G g).card ≤ 2*(insert g (ball G g)).card

def few (G : Network V) :=
  mass (RegularB50.triangle G) ≤ (Fintype.card V:ℝ)/2048

variable (H : Data (Fintype.card V) d ℓ)
include H

theorem local_bound :
    uniform d (fun G : Network V => ¬simple G) ≤ cost (Fintype.card V) d 4 2 := by
  refine AllG50.any H (by decide) (by decide) ?_
  intro G h
  rcases not_and_or.mp h with h|h
  · push Not at h
    obtain ⟨g,he⟩ := h
    rw [InsideI50.incid] at he
    exact ⟨g,OneG50.from_nb (t:=2) (by omega)⟩
  push Not at h
  obtain ⟨g,x,hx,he⟩ := h
  exact ⟨g,CommonG50.common hx he⟩

theorem five :
    uniform d (fun G : Network V => ¬bounded G 5) ≤ cost (Fintype.card V) d 24 6 := by
  refine AllG50.any H (by decide) (by decide) ?_
  intro G h
  unfold bounded at h
  push Not at h
  obtain ⟨g,he⟩ := h
  exact ⟨g,WitnessG50.from_count (t:=6) he⟩

theorem single :
    uniform d (fun G : Network V => ¬unicyclic G) ≤ cost (Fintype.card V) d 8 2 := by
  refine AllG50.any H (by decide) (by decide) ?_
  intro G h
  unfold unicyclic at h
  push Not at h
  obtain ⟨g,he⟩ := h
  rw [card_insert_of_notMem (by simp [ball] : g ∉ ball G g)] at he
  exact ⟨g,WitnessG50.from_count (t:=2) he⟩

theorem triangles {a : ℝ} (ha : 0 < a) :
    uniform d (fun G : Network V => a < mass (RegularB50.triangle G)) ≤
      cost (Fintype.card V) d 2 1/a :=
  AllG50.many H (by decide) (by decide) ha fun _ _ => OneG50.triangle

theorem trees {a : ℝ} (ha : 0 < a) :
    uniform d (fun G : Network V => a < mass (extraAt G)) ≤
      cost (Fintype.card V) d 4 1/a :=
  AllG50.many H (by decide) (by decide) ha fun _ _ => WitnessG50.from_extra (t:=1)

theorem empirical :
    uniform d (fun G : Network V => ¬few G) ≤
      cost (Fintype.card V) d 2 1/((Fintype.card V:ℝ)/2048) := by
  have hn := H.hn
  simpa only [few,not_le] using
    triangles H (show 0 < (Fintype.card V:ℝ)/2048 by positivity)

end GeometryG50
#print axioms GeometryG50.local_bound
#print axioms GeometryG50.five
#print axioms GeometryG50.single
#print axioms GeometryG50.triangles
#print axioms GeometryG50.trees
#print axioms GeometryG50.empirical
