module
public import JSRowMean
public import JSCond
public import JSGroupLaw

@[expose] public section

/-! The row comparison combines exact symmetry of a fixed word with
an iid estimate. No assumption on the dependence of different rows. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 Real Filter
set_option maxHeartbeats 1450000

variable {q n m d : ℕ} {f : Fin n → Fin q} {w : Slots m → Fin q}
    {C : Stub (Fin n) d → Label (Fin q)} {i : Fin q}

theorem row_bound157 (hd : 0 < d) (hz : coreZone150 d q)
    (hi : 0 < Fintype.card (Row f i))
    (hw : HistBE50.freq w = fun i => HistBE50.freq f i * d)
    (P : (Row f i → JSTail.Word q d) → Prop) :
    (∑ C ∈ assignments d f w, JSTail.mass (iid118 (flags (JSCore.fraction d q)))
      (fun g => P (rowWord f i C g))) ≤ (assignments d f w).card *
      (loss115 0 q (2*d) n * exp q) *
        JSTail.mass (JSTail.classLaw d (rowLaw d f w i)) P := by
  have hh : ∑ j, profileRow w i j = Fintype.card (Row f i × Fin d) := by
    unfold profileRow
    rw [row_total,hw,Fintype.card_prod,Fintype.card_fin,row_card]
  have hn : 0 < Fintype.card (Row f i × Fin d) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_pos hi hd
  have ha := (JSCore.frac hd hz).1
  have hu : 3*JSCore.fraction d q ≤ 1 := by
    have ht := log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ d)
    unfold JSCore.fraction
    linarith only [show 0 ≤ (q:ℝ)*log d / d by positivity]
  have hcmp := JSCond.condition_class (incl f i d) hh hn ha hu P
  have he : ModeBE50.empirical (profileRow w i) (Fintype.card (Row f i × Fin d)) =
      rowLaw d f w i := by
    funext j
    rw [ModeBE50.empirical,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rfl
  rw [he] at hcmp
  let F := fun y : Stub (Row f i) d → Fin q =>
    ∑ g : Stub (Fin n) d → Bool, iid118 (flags (JSCore.fraction d q)) g *
      if P (fun v b => (y (v,b),g (incl f i d (v,b)))) then (1:ℝ) else 0
  have hh' := fair_sum (uniform_row d f w i) F (by
      rw [←mul_assoc]
      exact hcmp : ∑ y ∈ HistBE50.slice (Stub (Row f i) d) (profileRow w i), F y ≤
        _ * (exp (ModeBE50.price (Fin q) (Fintype.card (Stub (Row f i) d))) *
          JSTail.mass (JSTail.classLaw d (rowLaw d f w i)) P))
  have hp := JSTail.mass_nn (JSTail.iid_law (JSTail.iid_law
    (JSTail.marked_class hd hz (row_law hd hi hw)))) P
  refine le_trans ?_ (hh'.trans ?_)
  · apply sum_le_sum
    intro c _
    unfold F JSTail.mass
    apply sum_le_sum
    intro g _
    change (if P (rowWord f i c g) then iid118 (flags (JSCore.fraction d q)) g else 0) ≤
      iid118 (flags (JSCore.fraction d q)) g * (if P (rowWord f i c g) then 1 else 0)
    split <;> simp
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (row_cost n d f i) (Nat.cast_nonneg _)) hp

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.row_bound157
