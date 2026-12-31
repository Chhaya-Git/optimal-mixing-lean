module
public import ReachB50

@[expose] public section

/-! A one-sided balance estimate. When a colour is observed at
many long lists, its projected long-list mass cannot be very small. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace BalanceB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

open SiteB50 GateS50 MarginS50 QuotaB50

def balance (R ℓ : ℝ) (x : V) (s : LState G L) :=
  ∀ i, mean V C/2 ≤ actual R ℓ x s i → mean V C/64 ≤ predicted R ℓ x s i

def weight (R ℓ : ℝ) (x : V) (s : LState G L) (i : C) :=
  gate (beta V ℓ) (mean V C/64) (actual R ℓ x s i - mean V C/4) (predicted R ℓ x s i)

theorem bound (H : Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (R : ℝ) (x : V) (F : LState G L → ℝ) :
    beta V ℓ * part F (fun s => ¬balance R ℓ x s) ≤
      4 * ((Fintype.card V * error V ℓ) * normSq F + CostU50.cost x F) := by
  obtain ⟨ha,_,hq⟩ := quota H hn
  have he : 0 ≤ error V ℓ := by unfold error; positivity
  rw [← ReachB50.cost]
  refine ContractS50.bound (lab1 G L x) (weight R ℓ x) (obs R ℓ x) (SiteB50.unit R ℓ x)
    (fun _ _ _ => ind_nonneg _) (fun _ _ => GateS50.unit ha _ _ _) ?_ ?_ he _ ?_ F
  · intro v s t ht i
    have hu := ReachB50.close1 ht
    refine stable ha (sq_nonneg _) ?_ (ReachB50.pred_move H R x i hu)
    linarith only [ReachB50.actual_move H R x i hu]
  · intro s i hp
    obtain ⟨hm,ht⟩ := active ha hp
    simp only [SiteB50.project]
    change predicted R ℓ x s i ≤ actual R ℓ x s i / 4
    linarith only [ha,hq,hm,ht]
  intro s hs
  rw [balance,not_forall] at hs
  obtain ⟨i,hi⟩ := hs
  rw [Classical.not_imp] at hi
  have hm := hi.1
  refine ⟨i,GateS50.one ha ?_ ?_ (le_of_not_ge hi.2),?_⟩
  · linarith only [ha,hq]
  · linarith only [ha,hq,hm]
  change beta V ℓ ≤ actual R ℓ x s i
  linarith only [ha,hq,hm]

end BalanceB50
#print axioms BalanceB50.bound
