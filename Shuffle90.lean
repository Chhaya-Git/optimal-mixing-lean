module
public import Table89
public import SlotsBF50

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset SlotsBF50
variable {V I : Type*} [Fintype V] (d m : ℕ) (t : V → I) (z : V)

def stubIn : Positions d t z ↪ V × Fin d where
  toFun x := (x.1.val,x.2)
  inj' := by
    rintro ⟨x,j⟩ ⟨y,k⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2

theorem in_class (x : Positions d t z) : t (stubIn d t z x).1 = t z :=
  (mem_filter.mp x.1.property).2

def shuffle (P : Equiv.Perm (Positions d t z)) : Equiv.Perm (V × Fin d) :=
  P.viaFintypeEmbedding (stubIn d t z)

theorem shuffle_inside (P : Equiv.Perm (Positions d t z)) (x : Positions d t z) :
    shuffle d t z P (stubIn d t z x) = stubIn d t z (P x) :=
  Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _

theorem shuffle_outside (P : Equiv.Perm (Positions d t z)) (x : V × Fin d)
    (h : t x.1 ≠ t z) : shuffle d t z P x = x := by
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨y,rfl⟩
  exact h (in_class d t z y)

theorem shuffle_type (P : Equiv.Perm (Positions d t z)) (x : V × Fin d) :
    t (shuffle d t z P x).1 = t x.1 := by
  by_cases h : t x.1 = t z
  · let y : Positions d t z := (⟨x.1,mem_filter.mpr ⟨mem_univ _,h⟩⟩,x.2)
    change t (shuffle d t z P (stubIn d t z y)).1 = t x.1
    rw [shuffle_inside,in_class d t z,h]
  · rw [shuffle_outside d t z P x h]

def reshuffle (P : Equiv.Perm (Positions d t z)) : Equiv.Perm (Deals V d m) where
  toFun e := e.trans (shuffle d t z P).symm
  invFun e := e.trans (shuffle d t z P)
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

theorem same_word (P : Equiv.Perm (Positions d t z)) (e : Deals V d m) :
    t ∘ source (reshuffle d m t z P e) = t ∘ source e := by
  funext j
  simpa [source,reshuffle] using (shuffle_type d t z P ((shuffle d t z P).symm (e j))).symm

def opposite (s : Slots m) : Slots m := (s.1,!s.2)

def target (e : Deals V d m) (b : V × Fin d) :=
  (t ∘ source e) (opposite m (e.symm b))

def observed (e : Deals V d m) := target d m t e ∘ stubIn d t z

theorem target_shift (P : Equiv.Perm (Positions d t z)) (e : Deals V d m) (b : V × Fin d) :
    target d m t (reshuffle d m t z P e) b = target d m t e (shuffle d t z P b) := by
  unfold target
  rw [same_word]
  rfl

theorem observed_inside (P : Equiv.Perm (Positions d t z)) (e : Deals V d m) :
    observed d m t z (reshuffle d m t z P e) = observed d m t z e ∘ P := by
  funext b
  simp only [observed,Function.comp_apply,target_shift,shuffle_inside]

theorem observed_outside (P : Equiv.Perm (Positions d t z)) (e : Deals V d m)
    (x : V) (hne : t x ≠ t z) :
    observed d m t x (reshuffle d m t z P e) = observed d m t x e := by
  funext b
  simp only [observed,Function.comp_apply,target_shift]
  rw [shuffle_outside d t z P _ (by rw [in_class d t x]; exact hne)]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.same_word
#print axioms PaperB.Penalty87.observed_inside
#print axioms PaperB.Penalty87.observed_outside
