module
public import Factor90
public import Realise90

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset SlotsBF50
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α] [Nonempty V]
  {d M : ℕ} (c : V → α) (F Y : Finset V) (R : V → Finset α)

def drawScore (e : Deals V d M) (x : V) :=
  wordScore (R x) (fun j => observe (target d M (profile c F Y) e (x,j)))

def blockScore (d : ℕ) (z : V) (w : Positions d (profile c F Y) z → α × Bool × Bool) :=
  ∏ x : ↥(sourceClass (profile c F Y) z), wordScore (R x) (fun j => observe (w (x,j)))

omit [Fintype α] in
theorem split_scores (e : Deals V d M) :
    let t := profile c F Y
    let rep := Function.invFun t
    (∏ i ∈ Y.image t, blockScore c F Y R d (rep i) (observed d M t (rep i) e)) =
      ∏ x ∈ Y, drawScore c F Y R e x := by
  intro t rep
  refine Eq.trans ?_ (prod_fiberwise_of_maps_to
    (fun x hx => mem_image_of_mem t hx : ∀ x ∈ Y, t x ∈ Y.image t) (drawScore c F Y R e))
  apply prod_congr rfl
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  have ht : t (rep (t z)) = t z := Function.invFun_eq ⟨z,rfl⟩
  have he : sourceClass t (rep (t z)) = Y.filter (fun x => t x = t z) := by
    ext x
    simp only [sourceClass,mem_filter,mem_univ,true_and,ht]
    refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
    have hh := congrArg (fun a => a.2.2) h
    simpa [t,profile,hz] using hh
  rw [← he, ← prod_attach]
  rfl

/-- One simple witness identifies the histograms, but the sum includes
every deal with the same slot word, including non-simple ones. -/
theorem fibre_score (e : Deals V d M) (hs : EdgeBL50.Simple (source e) univ) :
    let t := profile c F Y
    let rep := Function.invFun t
    let Z := fibre d M t (t ∘ source e)
    let G := GraphBM50.network (source e)
    (∑ u ∈ Z, ∏ x ∈ Y, drawScore c F Y R u x) =
      Z.card * ∏ i ∈ Y.image t, classScore G d c F Y R (rep i) := by
  intro t rep Z G
  have hrep (i) (hi : i ∈ Y.image t) : t (rep i) = i :=
    Function.invFun_eq (by obtain ⟨x,_,hx⟩ := mem_image.mp hi; exact ⟨x,hx⟩)
  have ht := fibre_product d M t (blockScore c F Y R d) e (Y.image t) rep hrep
  refine Eq.trans (sum_congr rfl (fun u _ => (split_scores c F Y R u).symm)) (ht.trans ?_)
  apply congrArg (fun a : ℝ => (Z.card : ℝ) * a)
  apply prod_congr rfl
  intro i _
  rw [observed_table e hs]
  rfl

end PaperB.Penalty87
#print axioms PaperB.Penalty87.split_scores
#print axioms PaperB.Penalty87.fibre_score
