module
public import FiniteTotal115

@[expose] public section

/-! The empirical one- and two-colouring data satisfy every condition
used by the variational bounds whenever a decoration can be realised. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {V J A : Type} [Fintype V] [Nonempty V] [Fintype J] [Fintype A] {d q : ℕ}

def singleData115 (f : V → Fin q × (Fin d → Fin q)) : OneData114 d q :=
  (centre115 f,words115 f)

def pairedData115 (f : V → Cell q × (Fin d → Cell q)) : Data114 d q :=
  (fun i j => centre115 f (i,j),words115 f)

theorem single_feasible115 {f : V → Fin q × (Fin d → Fin q)}
    (hv : ∀ v, validOne114 (f v).1 (f v).2) (hr : rev115 f) :
    singleData115 f ∈ oneFeasible114 d q :=
  ⟨joint_box115 f,(centre_law115 f).total,words_sum115 f,
    words_zero115 f (E:=validOne114) hv,words_reverse115 f hr⟩

theorem paired_feasible115 {f : V → Cell q × (Fin d → Cell q)}
    (hv : ∀ v, valid (f v).1 (f v).2) (hr : rev115 f) :
    pairedData115 f ∈ feasible114 d q := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := joint_box115 f
  exact ⟨⟨⟨fun i j => h₁ (i,j),h₂⟩,fun i j => h₃ (i,j),h₄⟩,(centre_law115 f).total,
    words_sum115 f,words_zero115 f (E:=valid) hv,words_reverse115 f hr⟩

theorem single_rate115 (f : V → Fin q × (Fin d → Fin q)) (hd : 0 < d) :
    exponent115 f = onePhi114 (singleData115 f).1 (singleData115 f).2 := by
  rw [exponent115,joint_entropy115,ports_entropy115 f hd]
  rfl

theorem paired_rate115 (f : V → Cell q × (Fin d → Cell q)) :
    exponent115 f = phi (pairedData115 f).1 (pairedData115 f).2 := by
  have he : emp115 (ports115 f) =
      edgeLaw (pairedData115 f).1 (pairedData115 f).2 :=
    funext fun b => ports_eq115 f b.1 b.2
  rw [exponent115,joint_entropy115,he]
  rfl

def singleSet115 (V : Type) [Fintype V] (d q : ℕ) (U : Set (OneData114 d q)) :=
  univ.filter fun f : V → Fin q × (Fin d → Fin q) =>
    (∀ v, validOne114 (f v).1 (f v).2) ∧ singleData115 f ∈ U

def pairedSet115 (V : Type) [Fintype V] (d q : ℕ) (U : Set (Data114 d q)) :=
  univ.filter fun f : V → Cell q × (Fin d → Cell q) =>
    (∀ v, valid (f v).1 (f v).2) ∧ pairedData115 f ∈ U

theorem single_count115 (e : J × Bool ≃ V × Fin d) (hd : 0 < d)
    {U : Set (OneData114 d q)} {C : ℝ}
    (h : ∀ Z ∈ oneFeasible114 d q, Z ∈ U → onePhi114 Z.1 Z.2 ≤ C) :
    (∑ f ∈ singleSet115 V d q U, shuffle115 (ports115 f) (opp115 e Prod.swap)) ≤
      penalty115 q d (Fintype.card V) * exp ((Fintype.card V:ℝ)*C) := by
  have ht : Fintype.card (Fin q) = q := Fintype.card_fin q
  refine (histogram_total115 e _ hd (C:=C) ?_).trans_eq (by rw [ht])
  intro f hf hr
  obtain ⟨_,hv,hu⟩ := mem_filter.mp hf
  rw [single_rate115 f hd]
  exact h _ (single_feasible115 hv hr) hu

theorem paired_count115 (e : J × Bool ≃ V × Fin d) (hd : 0 < d)
    {U : Set (Data114 d q)} {C : ℝ}
    (h : ∀ Z ∈ feasible114 d q, Z ∈ U → phi Z.1 Z.2 ≤ C) :
    (∑ f ∈ pairedSet115 V d q U, shuffle115 (ports115 f) (opp115 e Prod.swap)) ≤
      penalty115 (q*q) d (Fintype.card V) * exp ((Fintype.card V:ℝ)*C) := by
  have ht : Fintype.card (Cell q) = q*q := by simp [Cell]
  refine (histogram_total115 e _ hd (C:=C) ?_).trans_eq (by rw [ht])
  intro f hf hr
  obtain ⟨_,hv,hu⟩ := mem_filter.mp hf
  rw [paired_rate115 f]
  exact h _ (paired_feasible115 hv hr) hu

end PaperB.Overlap107
#print axioms PaperB.Overlap107.single_feasible115
#print axioms PaperB.Overlap107.paired_feasible115
#print axioms PaperB.Overlap107.single_rate115
#print axioms PaperB.Overlap107.paired_rate115
#print axioms PaperB.Overlap107.single_count115
#print axioms PaperB.Overlap107.paired_count115
