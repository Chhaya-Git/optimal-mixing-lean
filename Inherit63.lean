module
public import Out63

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows63
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Pale61 Cut62
variable {a w u r ℓ m C₀ P : ℝ}
variable {R t : ℝ}

/- Zero weights off an induced subgraph, including isolated vertices. -/
omit [Fintype V] in
lemma induced_row (a : V → ℝ) (G : Network V) (X : Finset V) (x : V) :
    row G (Pale61.restrict X a) x = row (cut G X) a x ∨
      row G (Pale61.restrict X a) x = 0 := by
  by_cases h : x ∈ X
  · right; simp [row,Pale61.restrict,h]
  left
  unfold row
  rw [show Pale61.restrict X a x = a x by simp [Pale61.restrict,h]]
  congr 1
  change _ = ∑ y ∈ (if x ∈ X then ∅ else (G.nb x).filter (· ∉ X)), a y ^ 2
  rw [ite_eq_right h,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases k : y ∈ X <;> simp [Pale61.restrict,k]

theorem induced (h : Weak G L d) (hL : 0 ≤ L) (X : Finset V) :
    Weak (cut G X) L d := by
  intro p hp hv hr f
  rw [cut_form]
  refine h _ (fun x => ite_nonneg le_rfl (hp x)) (fun x => ?_) (fun x => ?_) f
  · by_cases b : x ∈ X <;> simp [b,hL,hv]
  rcases induced_row p G X x with a|a
  · exact a.trans_le (hr x)
  exact a.trans_le hL

end Rows63
