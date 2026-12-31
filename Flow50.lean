module
public import Spread50

@[expose] public section

/-! Two levels of redraws suffice when most configurations have
small mean collision cost. Both ordinary and marked versions use
the same sufficient condition. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45
open Rare44 Redraw48 Stable50 RootFlow50 Burden50 Moves49 Rates49
namespace Flow50
set_option maxHeartbeats 2300000
variable {V C : Type*} [Fintype V] [Fintype C]
    {G A : Network V} {L : V → Finset C} {ℓ K κ δ : ℝ}

def Good (ℓ : ℝ) (x : V) (s : LState G L) :=
  ∃ w : V → ℝ, (∀ y, 0 ≤ w y ∧ w y ≤ 3*ℓ) ∧
    20000 * ℓ * (∑ y, w y) ≤ Fintype.card V ∧
    ∀ v, ∀ y ∈ Shape45.I G v v x, price ℓ (output s y v) ≤ w y

def ordinary (G : Network V) (L : V → Finset C) (ℓ : ℝ) (x : V) :=
  mass (fun s : LState G L => ¬Good ℓ x s) ≤ 1/16 * Fintype.card (LState G L)

def weighted (u ℓ : ℝ) (f : LState G L → ℝ) :=
  ∑ x, ∑ i : ↥(L x), part (field (x:=x) (i:=i) u f) (fun s => ¬Good ℓ x s)

variable (H : Frame G L ℓ K) (hs : ∀ v, G.nb v ⊆ A.nb v)
    (hb : Centred45.residual A (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
include H hs hb

theorem low (s : LState G L) (x : V) (h : Good ℓ x s) : ¬wide G L ℓ x s := by
  obtain ⟨w,hw,hm,hc⟩ := h
  have hq : exp ℓ ≤ (Fintype.card C:ℝ)*ℓ := by
    have hq' : 0 < (Fintype.card C:ℝ) := Nat.cast_pos.mpr H.hq
    exact ((div_le_iff₀ hq').mp (H.window 0).hrℓ).trans_eq (mul_comm _ _)
  have he := Spread50.concentration H.min hq hs hb w hw hm
  let q := (Fintype.card C:ℝ)
  let P := Spread50.high G q w
  let Z v := Forecast50.pair (Stable50.A G L x v) (D G L x v) (Y G L ℓ v) s
  have hh (v : V) : Z v ≤ ind (P v) + 1/(1024*ℓ^10) := by
    by_cases h' : P v
    · rw [ind_pos h']
      have ht : Copy50.unitTest (Forecast50.pair (Stable50.A G L x v)
          (D G L x v) (Y G L ℓ v)) :=
        Copy50.unit _ (Copy50.unit _ (Copy50.indicator _))
      exact (ht s).2.trans (le_add_of_nonneg_right (by positivity))
    rw [ind_neg h',zero_add]
    refine (RootFlow50.forecast H s x v ?_).trans (Spread50.decays H.min)
    exact (sum_le_sum (hc v)).trans ((sum_le_sum_of_subset_of_nonneg
      (fun _ => Shape45.I_mem G) (fun y _ _ => (hw y).1)).trans (le_of_not_gt h'))
  refine not_lt.mpr ((sum_le_sum fun v _ => hh v).trans ?_)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  refine (add_le_add he le_rfl).trans_eq ?_
  unfold τ
  ring

include hn

theorem unmarked (x : V) (h : ordinary G L ℓ x) : Stationary45.empirical G L ℓ :=
  Empirical50.ordinary H hn x ((mass_mono fun s he h' => low H hs hb s x h' he).trans h)

theorem marked (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * energy (κ*ℓ) f)
    (h : weighted (κ*ℓ) ℓ f ≤ 1/16 * energy (κ*ℓ) f) :
    Graph49.empirical (κ*ℓ) ℓ f ≤ 1/8 * energy (κ*ℓ) f := by
  refine Empirical50.weighted H hn hκ hk f hδ hm (le_trans ?_ h)
  refine sum_le_sum fun x _ => sum_le_sum fun i _ => sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  by_cases ht : Good ℓ x s
  · rw [ind_neg (low (Moves49.frame H hban x i) hs hb s x ht)]
    exact ind_nonneg _
  rw [ind_pos ht]
  exact (Copy50.indicator _ s).2

end Flow50
#print axioms Flow50.low
#print axioms Flow50.unmarked
#print axioms Flow50.marked
