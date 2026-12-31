module
public import MarginB50

@[expose] public section

/-! The simultaneous estimate for all short users and the supply
of modest lists has a vanishing error even on the squared move fields. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace JointB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

open RowS50 GateS50 MarginS50 BulkB50

lemma short (H : Frame G L ℓ K) (hP : 1 ≤ P) (hpr : P ≤ R) (hr : cap P ≤ R)
    (hc : 2 * cap R ≤ ℓ) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hi : Classes A ℓ) (x : V) (F : LState G L → ℝ) :
    beta V ℓ * part F (exception P R ℓ) ≤
      4 * (Fintype.card V * error V ℓ * normSq F + exp ℓ * CostU50.cost x F) := by
  obtain ⟨ha,ha',_⟩ := values H.min hn
  let D v := lab (G:=G) L (Shape45.S G v v x) 0
  let Y (i : C) v (s : LState G L) := ind (shortUser R ℓ s i v)
  have he' : 0 ≤ error V ℓ := by unfold error; positivity
  refine (ContractS50.bound D (weight P R ℓ) Y (SelectS50.unit R ℓ) (fun _ _ _ => ind_nonneg _)
    (fun _ _ => GateS50.unit ha _ _ _) ?_ ?_ he' _ ?_ F).trans ?_
  · intro v s t ht i
    have hu := LocalS50.support (x:=x) (y:=v) ht
    exact stable ha (sq_nonneg _) (LocalS50.fine H R hu i) (LocalS50.coarse H P hu)
  · intro s i hp
    obtain ⟨hm,ht⟩ := active ha hp
    refine (PredictS50.all H hP hpr hr hc h hb hn hi s i x ht.le).trans ?_
    change _ ≤ mass (shortUser R ℓ s i) / 4
    linarith only [hm]
  · intro s hs
    obtain ⟨ht,hh⟩ := hs
    rw [few,not_forall] at hh
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,GateS50.one ha ha' (le_of_not_ge hi) ht,le_of_not_ge hi⟩
  change 4 * (_ + ∑ v, condVar (Q G L x v) F) ≤ _
  linarith only [SelectS50.cost H F x]


def Data (P R ℓ T : ℝ) (x : V) (s : LState G L) :=
  coarse P ℓ s ∧ BulkB50.bulk R ℓ T x s

variable (D : Hyp G A L P R ℓ W T K) (hr : regular G L ℓ x)
include D hr

theorem split (F : LState G L → ℝ) :
    part F (fun s => ¬Data P R ℓ T x s) ≤
      part F (fun s => ¬coarse P ℓ s) + part F (exception P R ℓ) +
      part F (fun s => ¬BalanceB50.balance R ℓ x s) := by
  simp only [part,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_add,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hi : ind (¬Data P R ℓ T x s) ≤ 1 := (Copy50.indicator _ _).2
  by_cases h : coarse P ℓ s
  · rw [ind_neg (not_not.mpr h),zero_add]
    by_cases he : few R ℓ s
    · by_cases hb : BalanceB50.balance R ℓ x s
      · rw [ind_neg (not_not.mpr (show Data P R ℓ T x s from ⟨h,sufficient D hr s he hb⟩))]
        exact add_nonneg (ind_nonneg _) (ind_nonneg _)
      rw [ind_pos hb]
      exact hi.trans (le_add_of_nonneg_left (ind_nonneg _))
    rw [ind_pos (show exception P R ℓ s from ⟨h,he⟩)]
    exact hi.trans (le_add_of_nonneg_right (ind_nonneg _))
  rw [ind_pos h]
  exact hi.trans ((le_add_of_nonneg_right (ind_nonneg _)).trans (le_add_of_nonneg_right (ind_nonneg _)))

theorem test (F : LState G L → ℝ) :
    beta V ℓ * part F (fun s => ¬Data P R ℓ T x s) ≤
      beta V ℓ * (part F (fun s => ¬coarse P ℓ s) + normSq F/ℓ) +
      8 * exp ℓ * CostU50.cost x F := by
  have ha := (MarginS50.values D.frame.min D.size).1
  have he := MarginB50.values D.frame.min D.size
  have h1 := short D.frame D.rank D.le D.lower D.upper D.induced D.spec D.size D.classes x F
  have h2 := BalanceB50.bound D.frame D.size R x F
  have h3 := le_mul_of_one_le_left (CostU50.nonneg x F)
    (Real.one_le_exp_iff.mpr D.frame.pos.le)
  have h4 := mul_le_mul_of_nonneg_right he (normSq_nn F)
  rw [div_mul_eq_mul_div,mul_div_assoc] at h4
  linarith only [h1,h2,h3,h4,mul_le_mul_of_nonneg_left (split D hr F) ha.le]

end JointB50
#print axioms JointB50.test
