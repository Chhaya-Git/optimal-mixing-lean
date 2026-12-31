module
public import Sort118
public import PairGap115

@[expose] public section

/-! Finite matching factor for vertex decorations with admissible letters. Reversal is necessary and sufficient. The product uses just one orientation per allowed type. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J] {d : ℕ}
  {N : C → Finset C}

def weight118 (J : Type) [Fintype J] (N : C → Finset C) (f : V → C × (Fin d → C)) :=
  (2:ℝ)^Fintype.card J * (Fintype.card J).factorial *
    (∏ b : reps118 N, ((hist115 (ports115 f) b.val).factorial:ℝ)) /
      (Fintype.card (V × Fin d)).factorial

theorem factor_ports118 [Nonempty V] (e : J × Bool ≃ V × Fin d)
    (hd : 0 < d) (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    (f : V → C × (Fin d → C)) (hv : ∀ v i, (f v).2 i ∈ N (f v).1) :
    shuffle115 (ports115 f) (opp115 e Prod.swap) =
      if rev115 f then weight118 J N f else 0 := by
  by_cases h : rev115 f
  · rw [ite_eq_left h]
    have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    have hr (b : reps118 N) :
        hist115 (ports115 f) (label118 N (b,true)) =
        hist115 (ports115 f) (label118 N (b,false)) := by
      have hx := h b.val.2 b.val.1
      unfold emp115 at hx
      have he := (div_left_inj' (by positivity : (Fintype.card (V × Fin d):ℝ) ≠ 0)).mp hx
      exact Nat.cast_injective (R:=ℝ) he
    have he (v : V × Fin d) : ports115 f v ∈ Set.range (label118 N) :=
      label_range118 hs hn (hv _ _)
    exact exact118 e (R:=Prod.swap) label_swap118 _ he hr
  rw [ite_eq_right h]
  apply le_antisymm
  · exact le_of_not_gt (fun hh => h (shuffle_rev115 e f hh))
  unfold shuffle115
  positivity

theorem factor_mean118 [Nonempty V] (e : J × Bool ≃ V × Fin d)
    (hd : 0 < d) (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    (T : Finset (V → C × (Fin d → C))) (hv : ∀ f ∈ T, ∀ v i, (f v).2 i ∈ N (f v).1) :
    pairMean115 e T = ∑ f ∈ T.filter rev115, weight118 J N f := by
  rw [pairMean_eq115,sum_filter]
  exact sum_congr rfl fun f hf => factor_ports118 e hd hs hn f (hv f hf)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.factor_ports118
#print axioms PaperB.Overlap107.factor_mean118
