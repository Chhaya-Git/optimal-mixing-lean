module
public import Birth56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}

variable {E D : Finset V}
def patch (E I J : Finset V) := (I \ E) ∪ (J ∩ E)

omit [Fintype V] in
lemma in_patch {I J : Finset V} (hx : x ∈ E) :
    x ∈ patch E I J ↔ x ∈ J := by simp [patch,hx]
omit [Fintype V] in
lemma off_patch {I J : Finset V} (hx : x ∉ E) :
    x ∈ patch E I J ↔ x ∈ I := by simp [patch,hx]

omit [Fintype V] in
lemma back (E I J : Finset V) :
    patch E (patch E I J) (patch E J I) = I := by
  ext j
  by_cases e : j ∈ E
  · rw [in_patch e,in_patch e]
  rw [off_patch e,off_patch e]

def Safe (G : Network V) (E D : Finset V) (y : V) :=
  ∀ j ∈ E, j ≠ y → ∀ z ∈ G.nb j, z ∉ E → z ∉ D

lemma patched (a : Safe G E D y) (h : ext D s = ext D r) (hy : y ∉ r.val) :
    good i t (patch E s.val r.val) := by
  have outside (j z : V) (hj : j ∈ E) (hz : z ∉ E) (ej : j ∈ r.val)
      (g : z ∈ G.nb j) (ez : z ∈ s.val) : False := by
    have n : j ≠ y := fun e => hy (e ▸ ej)
    exact r.property.2 j ej z g ((out.mp h z (a j hj n z g hz)).mp ez)
  constructor
  · intro j e
    by_cases v : j ∈ E
    · exact r.property.1 ((in_patch v).mp e)
    exact s.property.1 ((off_patch v).mp e)
  intro j ej z g ez
  by_cases hj : j ∈ E <;> by_cases hz : z ∈ E
  · exact r.property.2 j ((in_patch hj).mp ej) z g ((in_patch hz).mp ez)
  · exact outside j z hj hz ((in_patch hj).mp ej) g ((off_patch hz).mp ez)
  · exact outside z j hz hj ((in_patch hz).mp ez) ((G.sym _ _).mp g) ((off_patch hj).mp ej)
  exact s.property.2 j ((off_patch hj).mp ej) z g ((off_patch hz).mp ez)

lemma weight_patch (b : ℝ) (t : LState G S) (E I J : Finset V) :
    weight b t (patch E I J) * weight b t (patch E J I) = weight b t I * weight b t J := by
  have split (U W : Finset V) : weight b t (patch E U W) =
      weight b t (U \ E) * weight b t (W ∩ E) := by
    refine prod_union (disjoint_left.mpr fun x hx hy => ?_)
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  have join (U : Finset V) : weight b t (U \ E) * weight b t (U ∩ E) = weight b t U := by
    unfold weight
    rw [← prod_union (disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp hx).2 (mem_inter.mp hy).2),sdiff_union_inter]
  rw [split,split]
  calc
    _ = (weight b t (I \ E) * weight b t (I ∩ E)) *
        (weight b t (J \ E) * weight b t (J ∩ E)) := by ring
    _ = _ := by rw [join,join]
end Local56
