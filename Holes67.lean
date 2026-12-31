module
public import Graph66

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

def possible (x : V) (s : Space i t) := x ∈ domain t i ∧ ∀ y ∈ G.nb x, y ∉ s.val

def clear (T : Finset V) (s : Space i t) : ℝ := if Disjoint T s.val then 1 else 0

def chance (b : ℝ) (x : V) (s : Space i t) :=
  if possible x s then Star53.act b t x / (1 + Star53.act b t x) else 0

def prob (b : ℝ) (E T : Finset V) (s : Space i t) :=
  avg (mass b i t) (Local56.ext E) (clear T) s

def Fixed (E T : Finset V) (y : V) (s : Space i t) :=
  ∀ r : Space i t, Local56.ext E r = Local56.ext E s → Disjoint T r.val → (possible y r ↔ possible y s)

lemma stable (hy : y ∉ T) (j : Space i t) : clear T (toggle y j) = clear T j := by
  have e : Disjoint T (toggle y j).val ↔ Disjoint T j.val := by
    have h (v : V) (hv : v ∈ T) := out.mp (away (mem_singleton_self y) j) v
      (by simp only [mem_singleton]; rintro rfl; exact hy hv)
    exact ⟨fun a => disjoint_left.mpr fun v hv hv' =>
      disjoint_left.mp a hv ((h v hv).mpr hv'),fun a =>
      disjoint_left.mpr fun v hv hv' => disjoint_left.mp a hv ((h v hv).mp hv')⟩
  simp [clear,e]

lemma split_clear (y : V) (j : Space i t) :
    clear T j = clear (insert y T) j + occ y j * clear T j := by
  by_cases hv : y ∈ j.val <;> simp [clear,disjoint_insert_left,occ,hv]

lemma split_A (e : Fixed E T y s) (h : Local56.ext E r = Local56.ext E s) :
    A y r * clear T r = (if possible y s then (1:ℝ) else 0) * clear (insert y T) r := by
  by_cases hT : Disjoint T r.val
  · have v : available i t r.val y ↔ possible y s ∧ y ∉ r.val := by
      rw [← e r h hT]; unfold available possible; tauto
    by_cases e' : possible y s <;> simp [A,v,clear,hT,disjoint_insert_left,e']
  simp [clear,disjoint_insert_left,hT]
#print axioms split_A

end Vacant67
