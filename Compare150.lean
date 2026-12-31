module
public import Peel150
public import Threshold150

@[expose] public section

/-! A first-moment bound for proper colourings with empty core suffices
when it is smaller than the typical number of proper colourings.
For nonpositive comparison rates a single proper colouring suffices. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real Filter
set_option maxHeartbeats 1500000

def bad150 (q n : ℕ) (G : Network (Fin n)) (f : Fin n → Fin q) : Prop :=
  G.proper f ∧ ¬coreAt150 G f

def total150 (q n : ℕ) (G : Network (Fin n)) (f : Fin n → Fin q) : Prop :=
  G.proper f

theorem hasCore_of_lt150 {n q : ℕ} {G : Network (Fin n)}
    (h : number148 (bad150 q) n G < number148 (total150 q) n G) :
    hasCore148 G q := by
  by_contra hh
  apply h.not_ge
  apply Nat.cast_le.mpr
  apply card_le_card
  intro f hf
  obtain ⟨hu,hp⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨hu,hp,fun hc => hh ⟨⟨f,hp⟩,hc⟩⟩

theorem compare150 {d q : ℕ} {r : ℝ} (hd : 0 < d)
    (hm : Tendsto (fun n : ℕ => exp (-(n:ℝ)*r) * graphMean115 d (bad150 q n))
      (evenSizes115 d) (nhds 0))
    (h : r ≤ 0 ∨ likely137 d (fun n G => exp ((n:ℝ)*r) ≤ number148 (total150 q) n G)) :
    likely137 d (fun _ G => feasible140 G q → components140 G q) := by
  have hb := markov148 (bad150 q) hd hm
  rcases h with hr|ht
  · apply hb.mono
    refine Eventually.of_forall fun n G hbad hf => ?_
    obtain ⟨s⟩ := hf
    have hp : 1 ≤ number148 (total150 q) n G := by
      unfold number148
      rw [Nat.one_le_cast]
      apply card_pos.mpr
      exact ⟨s.val,mem_filter.mpr ⟨mem_univ _,s.property⟩⟩
    have he : exp ((n:ℝ)*r) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hr)
    exact components148 (hasCore_of_lt150 (hbad.trans_le (he.trans hp)))
  apply (hb.and ht).mono
  exact Eventually.of_forall fun _ _ he _ =>
    components148 (hasCore_of_lt150 (he.1.trans_le he.2))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.hasCore_of_lt150
#print axioms PaperB.Overlap107.compare150
