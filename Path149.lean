module
public import Main147

@[expose] public section

/-! The recolouring distance counts changes of colour. A heat-bath
step that leaves its input unchanged contributes no edge. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1200000

variable {V : Type} [Fintype V] {G : Network V} {q : ℕ}

/-- A path with exactly the indicated number of legal changes. -/
inductive steps149 (G : Network V) {q : ℕ} (s : G.State (Fin q)) :
    G.State (Fin q) → ℕ → Prop
  | refl : steps149 G s s 0
  | step {i j : G.State (Fin q)} {k : ℕ}
      (h : steps149 G s i k) (he : G.move univ i j) (hne : i ≠ j) :
      steps149 G s j (k+1)

def path149 (G : Network V) (s t : G.State (Fin q)) (k : ℕ) : Prop :=
  ∃ j ≤ k, steps149 G s t j

theorem steps_exist149 (hc : linked140 G q) (s t : G.State (Fin q)) :
    ∃ k, steps149 G s t k := by
  have h := hc s t
  induction h with
  | refl => exact ⟨0,.refl⟩
  | @tail i j _ he ih =>
    obtain ⟨k,hk⟩ := ih
    by_cases h : i = j
    · exact ⟨k,h ▸ hk⟩
    exact ⟨k+1,.step hk he h⟩

/-- The value on unreachable pairs is immaterial. -/
def dist149 (G : Network V) (s t : G.State (Fin q)) : ℕ :=
  if h : ∃ k, steps149 G s t k then Nat.find h else 0

theorem dist_steps149 (hc : linked140 G q) (s t : G.State (Fin q)) :
    steps149 G s t (dist149 G s t) := by
  have h := steps_exist149 hc s t
  rw [dist149,dite_eq_left h]
  exact Nat.find_spec h

theorem dist_path149 (hc : linked140 G q) (s t : G.State (Fin q)) :
    path149 G s t (dist149 G s t) :=
  ⟨_,le_rfl,dist_steps149 hc s t⟩

theorem dist_min149 {s t : G.State (Fin q)} {k : ℕ} (h : steps149 G s t k) :
    dist149 G s t ≤ k := by
  have h' : ∃ j, steps149 G s t j := ⟨k,h⟩
  rw [dist149,dite_eq_left h']
  exact Nat.find_min' h' h

theorem dist_le149 (hc : linked140 G q) (s t : G.State (Fin q)) (k : ℕ) :
    dist149 G s t ≤ k ↔ path149 G s t k := by
  constructor
  · exact fun h => ⟨_,h,dist_steps149 hc s t⟩
  rintro ⟨j,hj,h⟩
  exact (dist_min149 h).trans hj

theorem dist_self149 (G : Network V) (s : G.State (Fin q)) :
    dist149 G s s = 0 :=
  Nat.eq_zero_of_le_zero (dist_min149 .refl)

theorem dist_step149 (hc : linked140 G q) (s : G.State (Fin q))
    {i j : G.State (Fin q)} (he : G.move univ i j) :
    dist149 G s j ≤ dist149 G s i + 1 := by
  by_cases h : i = j
  · subst j
    exact Nat.le_succ _
  exact dist_min149 (.step (dist_steps149 hc s i) he h)

theorem dist_lip149 (hc : linked140 G q) (s : G.State (Fin q)) (v : V)
    (i j : G.State (Fin q)) (he : G.pin {v} i = G.pin {v} j) :
    |(dist149 G s i : ℝ) - dist149 G s j| ≤ 1 := by
  have hm : G.move univ i j :=
    ReachBB50.move (mem_univ v) fun _ hy => G.agree he hy
  have h₁ : (dist149 G s j:ℝ) ≤ dist149 G s i + 1 := by
    exact_mod_cast dist_step149 hc s hm
  have h₂ : (dist149 G s i:ℝ) ≤ dist149 G s j + 1 := by
    exact_mod_cast dist_step149 hc s (ReachBB50.reverse_move hm)
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.steps_exist149
#print axioms PaperB.Overlap107.dist_steps149
#print axioms PaperB.Overlap107.dist_path149
#print axioms PaperB.Overlap107.dist_min149
#print axioms PaperB.Overlap107.dist_le149
#print axioms PaperB.Overlap107.dist_self149
#print axioms PaperB.Overlap107.dist_step149
#print axioms PaperB.Overlap107.dist_lip149
