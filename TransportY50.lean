module
public import MovesY50

@[expose] public section

/-! A family closed under transfers into a second family has
cardinality at most that of the second family, provided the two
degrees start in strict order. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace TransportY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open GraphY50 DegreeY50 SwitchY50 MovesY50

variable {X Y : Family V} {e : Move V}

lemma inverse (h : e ∈ moves X a b) : move b a (move a b e) = e := by
  have he := (MovesY50.mem.mp h).2
  simp [move,SwitchY50.reverse he]

lemma injective (X : Family V) (a b : V) :
    Set.InjOn (move a b) ↑(moves X a b) := by
  intro e he f hf h
  exact (inverse he).symm.trans ((congrArg (move b a) h).trans (inverse hf))

theorem transfer (h : ∀ D ∈ X, deg D b < deg D a)
    (hs : ∀ D ∈ X, ∀ y ∈ eligible D a b, shift D a b y ∈ Y) :
    X.card ≤ Y.card := by
  have hi : (moves X a b).image (move a b) ⊆ moves Y b a := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    obtain ⟨hx,hy⟩ := MovesY50.mem.mp he
    exact MovesY50.mem.mpr ⟨hs _ hx _ hy,back hy⟩
  have ht : (X.card:ℝ) ≤ Y.card := calc
    _ = ∑ e ∈ moves X a b, wt a b e := (full h).symm
    _ ≤ ∑ e ∈ moves X a b, wt b a (move a b e) := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨hx,hy⟩ := MovesY50.mem.mp he
      exact one_div_le_one_div_of_le
        (Nat.cast_pos.mpr (card_pos.mpr ⟨_,back hy⟩))
        (Nat.cast_le.mpr (number hy (h _ hx)))
    _ = ∑ f ∈ (moves X a b).image (move a b), wt b a f :=
      (sum_image (f:=wt b a) (injective X a b)).symm
    _ ≤ ∑ f ∈ moves Y b a, wt b a f := sum_le_sum_of_subset_of_nonneg hi
      (fun _ _ _ => by unfold wt; positivity)
    _ ≤ _ := weight Y b a
  exact_mod_cast ht

end TransportY50
#print axioms TransportY50.transfer
