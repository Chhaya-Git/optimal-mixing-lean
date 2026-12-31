module
public import Many67

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Vacant67
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t} {E T : Finset V}

open Next57 Raise58
variable (N : Network V) (bad : Space i t → Prop)

def zone (G N : Network V) (x : V) := ball G x ∪ (N.nb x).biUnion (ball G)

def hit (bad : Space i t → Prop) (j : Space i t) : ℝ :=
  if bad j then 1 else 0

def mask (x : V) (j : Space i t) : ℝ :=
  if ∃ k : Space i t, Local56.ext (zone G N x) k = Local56.ext (zone G N x) j ∧ bad k
    then 1 else 0

lemma outside (D : Finset V) (h : D ⊆ zone G N x) :
    reads (Local56.ext D) (mask N bad x) := by
  intro v w h'
  have e : Local56.ext (zone G N x) v = Local56.ext (zone G N x) w :=
    out.mpr fun z hz => out.mp h' _ (fun j => hz (h j))
  unfold mask; rw [e]

lemma sees (x : V) : Mark N x (mask N bad x) := by
  refine ⟨outside N bad _ subset_union_left,?_,?_,?_⟩
  · intro y hy
    refine outside N bad _ (union_subset subset_union_left ?_)
    exact fun z hz => mem_union_right _ (mem_biUnion.mpr ⟨y,hy,hz⟩)
  · intro j; unfold mask; split <;> norm_num
  intro j; unfold mask; split <;> norm_num

lemma cover (x : V) (j : Space i t) : hit bad j ≤ mask N bad x j := by
  by_cases h : bad j
  · unfold mask hit
    rw [ite_eq_left h,ite_eq_left (by exact ⟨j,rfl,h⟩)]
  simp [hit,h,(sees N bad x).2.2.1 j]
#print axioms sees

end Vacant67
