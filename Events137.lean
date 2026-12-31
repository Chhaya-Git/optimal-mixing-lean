module
public import Main135
public import Main110

@[expose] public section

/-! Finite simultaneous events on simple regular graphs, without an assumption of nonempty ensembles. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {d : ℕ}

def likely137 (d : ℕ) (A : ∀ n, Network (Fin n) → Prop) :=
  Tendsto (fun n => EnsembleY50.uniform d (A n)) (evenSizes115 d) (nhds 1)

theorem unit137 {V : Type} [Fintype V] (d : ℕ) (A : Network V → Prop) :
    EnsembleY50.uniform d A ≤ 1 := by
  unfold EnsembleY50.uniform
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem likely137.mono {A B : ∀ n, Network (Fin n) → Prop}
    (ha : likely137 d A) (h : ∀ᶠ n in evenSizes115 d, ∀ G, A n G → B n G) : likely137 d B := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha tendsto_const_nhds _
    (Eventually.of_forall fun n => unit137 d _)
  filter_upwards [h] with n hn
  exact umono135 d hn

theorem likely137.and {A B : ∀ n, Network (Fin n) → Prop}
    (ha : likely137 d A) (hb : likely137 d B) : likely137 d (fun n G => A n G ∧ B n G) := by
  unfold likely137 at *
  have ht := (ha.add hb).sub_const 1
  rw [add_sub_cancel_right] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds _
    (Eventually.of_forall fun n => unit137 d _)
  refine Eventually.of_forall fun n => sub_le_iff_le_add.mpr ?_
  refine le_trans ?_ (add_le_add le_rfl (unit137 d (fun G => A n G ∨ B n G)))
  unfold EnsembleY50.uniform
  rw [←add_div,←add_div,←sum_boole,←sum_boole,←sum_boole,←sum_boole,
    ←sum_add_distrib,←sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun G _ => ?_) (by positivity)
  by_cases a : A n G <;> by_cases b : B n G <;> simp [a,b]

theorem likely137.all {A : ∀ n, Network (Fin n) → Prop} (ha : likely137 d A)
    (S : Finset ℕ) (B : ℕ → ∀ n, Network (Fin n) → Prop)
    (h : ∀ q ∈ S, likely137 d (B q)) :
    likely137 d (fun n G => A n G ∧ ∀ q ∈ S, B q n G) := by
  induction S using Finset.induction_on with
  | empty => simpa using ha
  | @insert a S _ ih =>
    apply ((ih (fun q hq => h q (mem_insert_of_mem hq))).and (h a (mem_insert_self _ _))).mono
    exact Eventually.of_forall fun _ _ hx => ⟨hx.1.1,fun q hq =>
      (mem_insert.mp hq).elim (fun he => he.symm ▸ hx.2) (hx.1.2 q)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.unit137
#print axioms PaperB.Overlap107.likely137.mono
#print axioms PaperB.Overlap107.likely137.and
#print axioms PaperB.Overlap107.likely137.all
