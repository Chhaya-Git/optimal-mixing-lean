module
public import Few50Replay

@[expose] public section

/-! Conditional laws for a uniform bijection with a specified set of unexposed positions. -/
noncomputable section
open scoped Classical
open Finset Real
namespace CellBI50
set_option maxHeartbeats 1800000
variable {X Y : Type*} [Fintype X] [Fintype Y]
    {S : Finset (X ≃ Y)} {A : Finset X} {e : X ≃ Y} {x : X} {y z : Y}
    {F : (X ≃ Y) → ℝ} {a b c r u v : ℝ}

def cell (A : Finset X) (g : X → Y) :=
  (univ : Finset (X ≃ Y)).filter (fun e : X ≃ Y => ∀ i ∉ A, e i = g i)

def part (S : Finset (X ≃ Y)) (x : X) (y : Y) :=
  S.filter (fun e : X ≃ Y => e x = y)

def flip (y z : Y) (e : X ≃ Y) := e.trans (Equiv.swap y z)

def changes (F : (X ≃ Y) → ℝ) :=
  ∀ (e : X ≃ Y) (y z : Y), F e ≤ F (flip y z e)+2

variable {g : X → Y}

lemma mem : e ∈ cell A g ↔ ∀ i ∉ A, e i = g i := by simp [cell]

omit [Fintype X] [Fintype Y] in
lemma member : e ∈ part S x y ↔ e ∈ S ∧ e x = y := mem_filter

omit [Fintype X] [Fintype Y] in
lemma same (e : X ≃ Y) (y z : Y) : flip z y (flip y z e) = e := by
  ext i
  simp [flip,Equiv.swap_comm z y]

lemma child (hx : x ∈ A) (g : X → Y) (y : Y) :
    part (cell A g) x y = cell (A.erase x) (Function.update g x y) := by
  ext e
  rw [member,mem,mem]
  constructor
  · rintro ⟨h,hy⟩ i hi
    by_cases he : i = x
    · subst i;simpa using hy
    rw [Function.update_of_ne he]
    exact h i (fun ht => hi (mem_erase.mpr ⟨he,ht⟩))
  intro h
  refine ⟨fun i hi => ?_,by simpa using h x (notMem_erase x A)⟩
  have he : i ≠ x := by rintro rfl; exact hi hx
  simpa [he] using h i (fun ht => hi (mem_erase.mp ht).2)

lemma swap (hx : x ∈ A) (hz : (part (cell A g) x z).Nonempty)
    (he : e ∈ part (cell A g) x y) : flip y z e ∈ part (cell A g) x z := by
  obtain ⟨h,he⟩ := member.mp he
  obtain ⟨b,hb⟩ := hz
  obtain ⟨hb,hbz⟩ := member.mp hb
  refine member.mpr ⟨mem.mpr (fun i hi => ?_),by simp [flip,he]⟩
  have hi' : i ≠ x := by rintro rfl; exact hi hx
  have hy : e i ≠ y := he ▸ e.injective.ne hi'
  have ht : e i ≠ z := by
    rw [mem.mp h i hi,← mem.mp hb i hi,← hbz]
    exact b.injective.ne hi'
  rw [flip,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hy ht]
  exact mem.mp h i hi

lemma bijection (hx : x ∈ A) (hy : (part (cell A g) x y).Nonempty)
    (hz : (part (cell A g) x z).Nonempty) :
    Set.BijOn (flip (X:=X) y z) ↑(part (cell A g) x y) ↑(part (cell A g) x z) := by
  refine ⟨fun _ => swap hx hz,?_,?_⟩
  · intro e _ e' _ h
    exact (same e y z).symm.trans ((congrArg (flip z y) h).trans (same e' y z))
  intro e he
  exact ⟨flip z y e,swap hx hy he,same e z y⟩

end CellBI50
#print axioms CellBI50.bijection
