module
public import JSCondRestrict

@[expose] public section

/-! Transfer an arbitrary event on a marked colour class from iid words to
a fixed histogram of labels. The embedding into the global sequence of
marks incurs no likelihood cost. Only the labels require conditioning. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSCond
open Real Finset JSTail HistBE50 ModeBE50
set_option maxHeartbeats 1500000

variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]
    {d q : ℕ} {a : ℝ} {hist : Fin q → ℕ}

theorem flags_law (ha : 0 ≤ a) (hu : 3*a ≤ 1) : Law (Peel.flags a) := by
  refine ⟨fun _ => ite_nonneg (by positivity) (sub_nonneg.mpr hu), ?_⟩
  simp [Peel.flags]

theorem condition_class (e : V × Fin d ↪ X)
    (hh : ∑ j, hist j = Fintype.card (V × Fin d)) (hn : 0 < Fintype.card (V × Fin d))
    (ha : 0 ≤ a) (hu : 3*a ≤ 1) (E : (V → Word q d) → Prop) :
    (∑ y ∈ slice (V × Fin d) hist, ∑ g : X → Bool, iid118 (Peel.flags a) g *
      (if E (fun v b => (y (v,b),g (e (v,b)))) then (1:ℝ) else 0)) ≤
    (slice (V × Fin d) hist).card * exp (price (Fin q) (Fintype.card (V × Fin d))) *
      mass (iid118 (iid118 (marked a (empirical hist (Fintype.card (V × Fin d)))))) E := by
  let p := empirical hist (Fintype.card (V × Fin d))
  let T (w : V → Word q d) := if E w then (1:ℝ) else 0
  let P (w : V × Fin d → Fin q × Bool) := T (fun v b => w (v,b))
  let F (y : V × Fin d → Fin q) := ∑ g : X → Bool, iid118 (Peel.flags a) g *
    T (fun v b => (y (v,b),g (e (v,b))))
  have hb := flags_law ha hu
  have hF (y) : 0 ≤ F y := sum_nonneg fun g _ =>
    mul_nonneg ((iid_law hb).nn g) (ite_nonneg zero_le_one le_rfl)
  have he : DrawO50.E p F = mass (iid118 (iid118 (marked a p))) E := by
    have hf (y : V × Fin d → Fin q) : F y = ∑ g : V × Fin d → Bool,
        iid118 (Peel.flags a) g * P (fun t => (y t,g t)) :=
      restrict_marks hb e (fun g => P (fun t => (y t,g t)))
    refine Eq.trans (b:=∑ y : V × Fin d → Fin q, iid118 p y * F y) ?_ ?_
    · rw [DrawO50.E]
      exact sum_congr (by ext; simp) fun _ _ => rfl
    simp_rw [hf]
    rw [independent_pair p (Peel.flags a) P]
    refine Eq.trans (curry_pair (marked a p) T) ?_
    rw [mass]
    refine sum_congr (by ext; simp) fun w _ => ?_
    unfold T
    split <;> simp
  have ht := (div_le_iff₀ (Penalty87.histogram_card_pos hh hn)).mp
    (Penalty87.histogram_expect_upper hh hn F hF)
  rw [he] at ht
  exact ht.trans_eq (by unfold p; ring)

end PaperB.Overlap107.JSCond
#print axioms PaperB.Overlap107.JSCond.flags_law
#print axioms PaperB.Overlap107.JSCond.condition_class
