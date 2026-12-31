module
public import Event96

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Rare44 Real Penalty87 PlanE50
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s : V → Option C} {G : Network V} {A : V → Finset (Option C)}
    {Z : Finset V} {m u : ℝ} {x y w : V} {k : ℕ} {o : C}

/-- Delete all edges incident with the exterior. -/
def inside (G : Network V) (s : V → Option C) := Free45.cut G (active s none)ᶜ

omit [Fintype C] in
theorem mem_inside :
    y ∈ (inside G s).nb x ↔ s x ≠ none ∧ s y ≠ none ∧ y ∈ G.nb x := by
  simp only [inside,Free45.mem_cut,mem_compl,not_not,mem_active]

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem colour_get (s : V → Option C) (o : C) {x : V} (hx : s x ≠ none) :
    some ((s x).getD o) = s x := by
  cases h : s x with
  | none => contradiction
  | some _ => rfl

/-- The arbitrary fill colour o is only used on isolated exterior sites.
The ban is inactive since the extra set is empty. -/
def asPlan (hs : Admissible G none A s) (Z : Finset V) (o : C) (w : V) :
    Plan (inside G s) C where
  state := ⟨fun y => (s y).getD o, by
    intro x y hy he
    obtain ⟨hx,hy',hy⟩ := mem_inside.mp hy
    exact hs.proper x hx y hy ((colour_get s o hy').symm.trans
      ((congrArg some he.symm).trans (colour_get s o hx)))⟩
  pins := Z
  mark := w
  extra := ∅
  ban := o

theorem plan_legal (hs : Admissible G none A s) (hx : s x ≠ none)
    (ha : A x = univ) (i : C) :
    i ∈ (asPlan hs Z o w).names x ↔ some i ∈ (actual G none A s).legal x := by
  rw [Plan.names_iff,hs.list hx]
  have hnot : x ∉ (asPlan hs Z o w).extra := notMem_empty _
  simp only [hnot,false_implies,and_true,ha,mem_univ,true_and,ne_eq,Option.some_ne_none,
    not_false_eq_true]
  constructor
  · intro h y hy he
    have hy' : s y ≠ none := by rw [he]; simp
    exact h y (mem_inside.mpr ⟨hx,hy',hy⟩) (Option.some.inj
      (he.symm.trans (colour_get s o hy').symm))
  · intro h y hy he
    obtain ⟨_,hy',hy⟩ := mem_inside.mp hy
    exact h y hy ((colour_get s o hy').symm.trans (congrArg some he.symm))

theorem plan_card (hs : Admissible G none A s) (hx : s x ≠ none)
    (ha : A x = univ) :
    ((asPlan hs Z o w).names x).card = size G none A s x := by
  have he : ((asPlan hs Z o w).names x).image some = (actual G none A s).legal x := by
    ext i
    cases i with
    | none => simp [hs.list hx]
    | some i => simp [plan_legal hs hx ha]
  rw [← actual_size,← he,card_image_of_injective _ (fun _ _ h => Option.some.inj h)]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.asPlan
#print axioms PaperB.Redraw93.plan_legal
#print axioms PaperB.Redraw93.plan_card
