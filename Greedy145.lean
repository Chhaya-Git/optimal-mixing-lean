module
public import Defs144

@[expose] public section

/-! First pass of the sampler. A vertex gets the least name unused by its
earlier neighbours, or is skipped if every name occurs there. -/
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1200000
variable {n k : ℕ} {G H : Network (Fin n)}

def least145 (S : Finset (Fin k)) : Option (Fin k) :=
  if h : S.Nonempty then some (S.min' h) else none

def greedy145 (G : Network (Fin n)) (k : ℕ) (v : Fin n) : Option (Fin k) :=
  let prior (u : Fin n) := if _h : u < v then greedy145 G k u else none
  least145 (univ.filter (fun i => some i ∉ (G.nb v).image prior))
termination_by v.val
decreasing_by exact _h

def fresh145 (G : Network (Fin n)) (k : ℕ) (v : Fin n) : Finset (Fin k) :=
  univ.filter (fun i => ¬∃ u ∈ G.nb v, u < v ∧ greedy145 G k u = some i)

theorem step145 (G : Network (Fin n)) (k : ℕ) (v : Fin n) :
    greedy145 G k v = least145 (fresh145 G k v) := by
  rw [greedy145]
  dsimp only [fresh145]
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,mem_image,not_iff_not]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  by_cases hu : u < v <;> simp [hu]

theorem fresh_mem145 {v : Fin n} {i : Fin k} :
    i ∈ fresh145 G k v ↔ ¬∃ u ∈ G.nb v, u < v ∧ greedy145 G k u = some i := by
  simp only [fresh145,mem_filter,mem_univ,true_and]

theorem skip145 (G : Network (Fin n)) (k : ℕ) (v : Fin n) :
    greedy145 G k v = none ↔
      ∀ i : Fin k, ∃ u ∈ G.nb v, u < v ∧ greedy145 G k u = some i := by
  rw [step145,least145]
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    exact iff_of_false (by simp) (fun hw => fresh_mem145.mp hi (hw i))
  · rename_i h
    exact iff_of_true rfl fun i => by
      by_contra hi
      exact h ⟨i,fresh_mem145.mpr hi⟩

theorem first145 {v : Fin n} {i : Fin k} (hv : greedy145 G k v = some i) :
    i ∈ fresh145 G k v ∧ ∀ j ∈ fresh145 G k v, i ≤ j := by
  rw [step145,least145] at hv
  split at hv
  · rename_i h
    cases Option.some.inj hv
    exact ⟨min'_mem _ h,fun j hj => min'_le _ j hj⟩
  · contradiction

theorem proper145 {v u : Fin n} {i : Fin k} (hu : u ∈ G.nb v)
    (hv : greedy145 G k v = some i) : greedy145 G k u ≠ some i := by
  intro hj
  rcases lt_trichotomy u v with h|h|h
  · exact fresh_mem145.mp (first145 hv).1 ⟨u,hu,h,hj⟩
  · exact G.loopless v (h ▸ hu)
  · exact fresh_mem145.mp (first145 hj).1 ⟨v,(G.sym v u).mp hu,h,hv⟩

theorem agree145 (k : ℕ) {v : Fin n}
    (h : ∀ a b : Fin n, a < v → b < v → (b ∈ G.nb a ↔ b ∈ H.nb a)) :
    ∀ x < v, greedy145 G k x = greedy145 H k x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx
    rw [step145,step145 H]
    congr 1
    ext i
    rw [fresh_mem145,fresh_mem145]
    refine not_congr (exists_congr fun u => ?_)
    by_cases hu : u < x
    · rw [h x u hx (hu.trans hx),ih u hu (hu.trans hx)]
    · simp [hu]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.step145
#print axioms PaperB.Overlap107.fresh_mem145
#print axioms PaperB.Overlap107.skip145
#print axioms PaperB.Overlap107.first145
#print axioms PaperB.Overlap107.proper145
#print axioms PaperB.Overlap107.agree145
