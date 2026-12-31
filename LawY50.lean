module
public import GraphY50

@[expose] public section

/-! The finite product law as a weighted count of simple graphs. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace LawY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

open EdgesT50 GraphY50 PatternY50

def seen (s : Sample V) : Links V := (GraphY50.all V).filter (fun e => s e = true)

lemma seen_sub (s : Sample V) : seen s ⊆ GraphY50.all V := filter_subset _ _

lemma realizes (s : Sample V) : graphOf (seen s) = graph s := by
  refine GraphY50.ext fun a => ?_
  ext b
  rw [edge_valid (seen_sub s),seen,mem_filter,GraphY50.mem,edge,ne_comm]

lemma occurs_iff {D : Links V} (h : D ⊆ GraphY50.all V) (s : Sample V) :
    occurs (GraphY50.all V) D s ↔ seen s = D := by
  constructor
  · intro he
    ext e
    rw [seen,mem_filter]
    by_cases hn : e ∈ GraphY50.all V
    · simp [hn,he e hn]
    have hd : e ∉ D := fun ht => hn (h ht)
    simp [hd,hn]
  intro he e hn
  rw [← he]
  simp [seen,hn]

lemma point (Q : Network V → Prop) (s : Sample V) :
    ind (Q (graph s)) =
      ∑ D ∈ (GraphY50.all V).powerset,
        ind (Q (graphOf D)) * ind (occurs (GraphY50.all V) D s) := by
  rw [sum_eq_single_of_mem (seen s) (mem_powerset.mpr (seen_sub s)),realizes,
    ind_pos ((occurs_iff (seen_sub s) s).mpr rfl),mul_one]
  intro D hD h
  rw [ind_neg (fun he => h ((occurs_iff (mem_powerset.mp hD) s).mp he).symm),mul_zero]

theorem law (p : ℝ) (Q : Network V → Prop) :
    ExposeT50.prob p (fun s => Q (graph s)) =
      ∑ D ∈ (GraphY50.all V).powerset,
        ind (Q (graphOf D)) * weight p (GraphY50.all V).card D.card := by
  simp_rw [ExposeT50.prob,point Q]
  unfold GraphY50.all
  rw [TrialsT50.fin_sum]
  refine sum_congr rfl fun D hD => ?_
  rw [BitsT50.mul,atom p (mem_powerset.mp hD)]

end LawY50
#print axioms LawY50.law
