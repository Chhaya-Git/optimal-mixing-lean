module
public import Graph124
public import Cells125

@[expose] public section

/-! A small lower tail on simple pairings bounds the uniform regular graph
probability of any event forcing that lower tail on simple deals. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset SlotsBF50
set_option maxHeartbeats 1500000

def uniformWeight125 (A : Type) [Fintype A] (_ : A) : ℝ := 1/(Fintype.card A:ℝ)

theorem uniform_law125 (A : Type) [Fintype A] [Nonempty A] : Law (uniformWeight125 A) := by
  refine ⟨fun _ => by unfold uniformWeight125; positivity,?_⟩
  unfold uniformWeight125
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self (by positivity)]

theorem conditioning125 {V : Type} [Fintype V] {d m : ℕ} (hd : 0 < d)
    (hm : Fintype.card V*d = 2*m) (hn : 4*(d+1) ≤ Fintype.card V)
    (e : Deals V d m) (X : Equiv.Perm (V × Fin d) → ℝ) (P : Network V → Prop) (a : ℝ)
    (hr : ∀ σ, EdgeBL50.Simple (source (e.trans σ)) univ →
      P (GraphBM50.network (source (e.trans σ))) → X σ ≤ a) :
    exp (-4*(d:ℝ)^2) * EnsembleY50.uniform d P ≤
      bad125 (uniformWeight125 _) X (fun σ => EdgeBL50.Simple (source (e.trans σ)) univ) a := by
  refine (SimpleBM50.conditioning hd hm hn P).trans ?_
  rw [prob,←Fintype.card_congr (permDeals115 e),←sum_boole,
    ←Equiv.sum_comp (permDeals115 e),sum_div,bad125]
  refine sum_le_sum fun σ _ => ?_
  split
  · rename_i he
    split
    · exact le_rfl
    rename_i hf
    exact (hf ⟨he.1,hr σ he.1 he.2⟩).elim
  rw [zero_div]
  split
  · unfold uniformWeight125
    positivity
  exact le_rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.uniform_law125
#print axioms PaperB.Overlap107.conditioning125
