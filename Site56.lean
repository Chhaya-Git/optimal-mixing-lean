module
public import Tower56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}


def occ (x : V) (s : Space i t) := if x ∈ s.val then (1:ℝ) else 0
def A (x : V) (s : Space i t) := if available i t s.val x then (1:ℝ) else 0

lemma pos (hb : 0 < b) (s : Space i t) : 0 < mass b i t s :=
  Finset.prod_pos fun x _ => rate_pos hb x t

lemma remove (s : Space i t) (x : V) : good i t (s.val.erase x) := by
  refine ⟨Subset.trans (erase_subset _ _) s.property.1,?_⟩
  intro y hy z hz h
  exact s.property.2 y (mem_erase.mp hy).2 z hz (mem_erase.mp h).2

lemma freed (h : x ∈ s.val) : available i t (s.val.erase x) x :=
  ⟨s.property.1 h,notMem_erase _ _,
    fun y hy he => s.property.2 x h y hy (mem_erase.mp he).2⟩

def toggle (x : V) (s : Space i t) : Space i t :=
  if x ∈ s.val then ⟨s.val.erase x, remove s x⟩
  else if h : available i t s.val x then ⟨insert x s.val, grow s.property h⟩ else s

lemma pop (h : x ∈ s.val) : (toggle x s).val = s.val.erase x := by
  rw [toggle,ite_eq_left h]

lemma push (h : available i t s.val x) : (toggle x s).val = insert x s.val := by
  rw [toggle,ite_eq_right h.2.1,dite_eq_left h]

lemma twice (s : Space i t) : toggle x (toggle x s) = s := by
  by_cases v : x ∈ s.val
  · have a : available i t (toggle x s).val x := by rw [pop v]; exact freed v
    exact Subtype.ext (by rw [push a,pop v,insert_erase v])
  by_cases a : available i t s.val x
  · have e : x ∈ (toggle x s).val := by rw [push a]; exact mem_insert_self _ _
    exact Subtype.ext (by rw [pop e,push a,erase_insert v])
  simp [toggle,v,a]

end Local56
