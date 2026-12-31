module
public import Clean124
public import Main115
public import Valid124
public import Uniform124

@[expose] public section

/-! On simple deals the restricted count agrees with the graph count. Positive thresholds exclude all other deals. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open SlotsBF50 EdgeBL50
variable {V : Type} [Fintype V] {d q m : ℕ} {ε : ℝ}


theorem clean_eq124 (e : Deals V d m) (σ : Equiv.Perm (V × Fin d)) (q : ℕ) (ε : ℝ)
    (hs : Simple (source (e.trans σ)) univ) :
    cleanCount124 e σ q ε = Z115 q ε (GraphBM50.network (source (e.trans σ))) := by
  rw [cleanCount124,ite_eq_left hs,balancedCount118,Z115]
  congr 2
  ext c
  simp only [mem_filter,member124,valid_iff124,frozen_iff115 e σ hs]

theorem clean_graph124 (hd : 0 < d) (hm : Fintype.card V*d = 2*m)
    (hn : 4*(d+1) ≤ Fintype.card V) (e : Deals V d m) (q : ℕ) (ε r : ℝ)
    {a : ℝ} (ha : 0 < a) :
    (∑ σ, if a ≤ exp (-r)*cleanCount124 e σ q ε then (1:ℝ) else 0) /
        Fintype.card (Equiv.Perm (V × Fin d)) ≤
      EnsembleY50.uniform d (fun G : Network V => a ≤ exp (-r)*Z115 q ε G) := by
  refine uniform124 hd hm hn e _ (fun σ => a ≤ exp (-r)*cleanCount124 e σ q ε) ?_
  intro σ h
  have hs : Simple (source (e.trans σ)) univ := by
    by_contra ht
    rw [cleanCount124,ite_eq_right ht,mul_zero] at h
    exact ha.not_ge h
  rw [clean_eq124 e σ q ε hs] at h
  exact ⟨hs,h⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.clean_eq124
#print axioms PaperB.Overlap107.clean_graph124
