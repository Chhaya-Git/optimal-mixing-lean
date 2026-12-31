module
public import GraphOrbit115

@[expose] public section

/-! A first moment bound for the probability of a frozen colouring may
be divided by q! because the relabelling action on frozen colourings is free. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {V : Type} [Nonempty V] [Fintype V] {G : Network V} {q d : ℕ} {c : V → Fin q}

theorem frozen115.state_count (h : frozen115 G c) :
    q.factorial ≤ (univ.filter fun s : G.State (Fin q) =>
      ∀ t, Relation.ReflTransGen (G.move univ) s t → t = s).card := by
  obtain ⟨S,hs,hS⟩ := h.components
  rw [←hs]
  exact card_le_card fun s h => mem_filter.mpr ⟨mem_univ _,(hS s h).2⟩

theorem frozen115.at_most (h : frozen115 G c) : q ≤ Fintype.card V := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective c h.surjective

theorem frozen_factorial_mean115 (V : Type) [Nonempty V] [Fintype V] (d q : ℕ) :
    (q.factorial:ℝ)*EnsembleY50.uniform d
      (fun G : Network V => ∃ c : V → Fin q, frozen115 G c) ≤
    graphMean115 d (frozen115 (V:=V) (q:=q)) := by
  rw [graphMean_eq115,EnsembleY50.uniform,←sum_boole,←mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun G _ => ?_) (by positivity)
  split
  · rename_i he
    obtain ⟨c,h⟩ := he
    rw [mul_one]
    exact_mod_cast h.factorial
  rw [mul_zero]
  exact Nat.cast_nonneg _

theorem frozen_probability115 (V : Type) [Nonempty V] [Fintype V] (d q : ℕ) :
    EnsembleY50.uniform d (fun G : Network V => ∃ c : V → Fin q, frozen115 G c) ≤
      graphMean115 d (frozen115 (V:=V) (q:=q)) / q.factorial := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos q)),mul_comm]
  exact frozen_factorial_mean115 V d q

theorem no_frozen_mean115 (V : Type) [Nonempty V] [Fintype V] (hd : d < q-1) :
    graphMean115 d (frozen115 (V:=V) (q:=q)) = 0 := by
  rw [graphMean_eq115]
  apply div_eq_zero_iff.mpr
  left
  refine sum_eq_zero fun G hg => Nat.cast_eq_zero.mpr (card_eq_zero.mpr ?_)
  apply filter_eq_empty_iff.mpr
  exact fun c _ h => no_frozen115 hd (EnsembleY50.mem.mp hg) ⟨c,h⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.frozen115.state_count
#print axioms PaperB.Overlap107.frozen115.at_most
#print axioms PaperB.Overlap107.frozen_factorial_mean115
#print axioms PaperB.Overlap107.frozen_probability115
#print axioms PaperB.Overlap107.no_frozen_mean115
