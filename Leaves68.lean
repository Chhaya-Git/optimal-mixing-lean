module
public import Switch68

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}
open Vacant67 Rows55
open Next57 (fill base)
variable {U : Finset V}

def leaves (x : V) (s : Space i t) :=
  (G.nb x).filter (available i t (Local56.ext (ball G x) s))

lemma freedom (h : Tree G x) (e : U ⊆ leaves x s) :
    good i t (Local56.ext (ball G x) s ∪ U) := by
  have o : Local56.ext (ball G x) s ⊆ s.val := sdiff_subset
  have r : ∀ v ∈ U, v ∈ G.nb x ∧ available i t (Local56.ext (ball G x) s) v :=
    fun v hv => mem_filter.mp (e hv)
  constructor
  · refine union_subset (Subset.trans o s.property.1) fun v hv => (r v hv).2.1
  intro v hv z hz ez
  rcases mem_union.mp hv with a|a <;> rcases mem_union.mp ez with c|c
  · exact s.property.2 v (o a) z hz (o c)
  · exact (r z c).2.2.2 v ((G.sym _ _).mp hz) a
  · exact (r v a).2.2.2 z hz c
  · exact h v (r v a).1 z hz (r z c).1

lemma filled (h : Tree G x) (e : U ⊆ leaves x s) :
    (fill (ball G x) s U).val = Local56.ext (ball G x) s ∪ U := by rw [fill,dite_eq_left (freedom h e)]

lemma inside (x : V) (e : U ⊆ leaves x s) : U ⊆ (ball G x) :=
  fun _ hv => mem_insert_of_mem (mem_filter.mp (e hv)).1

lemma exterior (h : Tree G x) (e : U ⊆ leaves x s) :
    Local56.ext (ball G x) (fill (ball G x) s U) = Local56.ext (ball G x) s := by
  refine out.mpr fun z hz => ?_
  have v : z ∉ U := fun a => hz (inside x e a)
  simp [filled h e,v,Local56.ext,hz]


lemma root (h : Tree G x) (e : U ⊆ leaves x s) :
    x ∉ (fill (ball G x) s U).val := by
  rw [filled h e]
  exact fun j => (mem_union.mp j).elim
    (fun v => (mem_sdiff.mp v).2 (mem_insert_self _ _))
    (fun v => G.loopless x (mem_filter.mp (e v)).1)

lemma invert (e : Local56.ext (ball G x) r = Local56.ext (ball G x) s) (v : x ∉ r.val) :
    r.val ∩ ball G x ⊆ leaves x s := by
  rw [leaves,← e]
  intro y hy
  obtain ⟨a,b⟩ := mem_inter.mp hy
  have hn := (mem_insert.mp b).resolve_left (by rintro rfl;exact v a)
  exact mem_filter.mpr ⟨hn,r.property.1 a,fun hv => (mem_sdiff.mp hv).2 b,
    fun z hz ez => r.property.2 _ a z hz (mem_sdiff.mp ez).1⟩
#print axioms invert

end Smooth68
