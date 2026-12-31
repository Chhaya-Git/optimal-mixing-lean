module
public import Single95
public import Price95
public import Joint95

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Independent44 Rare44

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    {s t : V → C} {G : Network V} {blank : C} {A : V → Finset C}
    {Q : Rule G blank A} {J : Finset V}

open Real
/-- Pay for the single-site estimate once per colour. The set of
active sites is fixed across a component. -/
theorem column_family [Nonempty V] (hs : Admissible G blank A s) {d : ℕ}
    (hr : ∀ x, (G.nb x).card = d) (he : 1 < d)
    (hu : ObserveU50.Classes G (log d)) :
    ∃ E : Finset (Class G blank A s),
      (E.card:ℝ) ≤ Fintype.card C *
        ((active s blank).card*((d:ℝ)+1)/(Fintype.card V*log d/d)^2*
          Fintype.card (Class G blank A s)) ∧
      ∀ w ∉ E, columns (actual G blank A w.val) (log d) := by
  let S := active s blank
  let r := fun i (w : Class G blank A s) => ∑ x ∈ S, col G blank A i x w.val
  let b := (Fintype.card V:ℝ)*log d/d
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := log_pos (by exact_mod_cast he : (1:ℝ)<d)
  have hb : 0 < b := by unfold b; positivity
  let bad := fun i => univ.filter (fun w : Class G blank A s => b < |r i w|)
  refine ⟨univ.biUnion bad,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_biUnion_le (s:=univ) (t:=bad))).trans
    rw [Nat.cast_sum]
    refine le_trans (sum_le_sum fun i _ => bad_states (r i) hb (column_second hs S i hr)) ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  · intro w hw
    refine col_implies hu blank A w.val (w.property.valid hs) ?_
    intro i
    rw [w.property.active_eq,exp_log hp]
    exact le_of_not_gt fun h =>
      hw (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.column_family
