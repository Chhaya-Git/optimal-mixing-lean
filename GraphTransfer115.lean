module
public import SimpleBM50
public import Histogram115

@[expose] public section

/-! Average a colouring count over uniform labelled regular graphs.
A fixed reference deal turns a uniform permutation into a uniform deal. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset SlotsBF50
set_option maxHeartbeats 1800000
variable {V A : Type} {m d : ℕ}

def permDeals115 (e : Deals V d m) : Equiv.Perm (V × Fin d) ≃ Deals V d m where
  toFun σ := e.trans σ
  invFun g := e.symm.trans g
  left_inv σ := by ext x <;> simp
  right_inv g := by ext x <;> simp

variable [Fintype V] [Fintype A]

theorem graph_transfer115 (hd : 0 < d) (h : Fintype.card V*d = 2*m)
    (hn : 4*(d+1) ≤ Fintype.card V) (e : Deals V d m)
    (P : Network V → (V → A) → Prop)
    (R : Equiv.Perm (V × Fin d) → (V → A) → Prop)
    (hr : ∀ σ c, EdgeBL50.Simple (source (e.trans σ)) univ →
      P (GraphBM50.network (source (e.trans σ))) c → R σ c) :
    exp (-4*(d:ℝ)^2) * (∑ c : V → A, EnsembleY50.uniform d (fun G => P G c)) ≤
      (∑ σ : Equiv.Perm (V × Fin d), ((univ.filter fun c : V → A => R σ c).card:ℝ)) /
        Fintype.card (Equiv.Perm (V × Fin d)) := by
  rw [mul_sum]
  simp_rw [←sum_boole]
  rw [sum_comm (s := univ) (t := univ) (f := fun σ c => if R σ c then (1:ℝ) else 0),
    sum_div]
  refine sum_le_sum fun c _ => ?_
  refine (SimpleBM50.conditioning hd h hn (fun G => P G c)).trans ?_
  rw [prob,←Fintype.card_congr (permDeals115 e),←sum_boole,←Equiv.sum_comp (permDeals115 e)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
  split
  · rename_i he
    exact (ite_eq_left (hr σ c he.1 he.2)).symm.le
  · exact ite_nonneg zero_le_one le_rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.permDeals115
#print axioms PaperB.Overlap107.graph_transfer115
