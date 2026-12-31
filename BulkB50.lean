module
public import ShortB50

@[expose] public section

/-! From positive density to the precise empirical test, excluding
sites near pins or the mark and those in triangles. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace BulkB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

open CoverB50 BalanceB50

def regular (G : Network V) (L : V → Finset C) (ℓ : ℝ) (x : V) :=
  mass (isolated G) ≤ (Fintype.card V:ℝ)/ℓ ∧
  mass (fun y => ¬eligible G L x y) ≤ (Fintype.card V:ℝ)/1024

def light (T ℓ : ℝ) (x : V) (s : LState G L) (v : V) :=
  eligible G L x v ∧ ShortB50.modest T ℓ s v

def bulk (R ℓ T : ℝ) (x : V) (s : LState G L) :=
  few R ℓ s ∧ (Fintype.card V:ℝ)/256 ≤ mass (light T ℓ x s)

structure Hyp (G A : Network V) (L : V → Finset C) (P R ℓ W T K : ℝ) : Prop where
  frame : Frame G L ℓ K
  size : exp ℓ ^ 6 ≤ Fintype.card V
  rank : 1 ≤ P
  lower : cap P ≤ R
  upper : 2 * cap R ≤ ℓ
  induced : Column50.Induced G A
  classes : Classes A ℓ
  spec : Centred45.residual A (exp ℓ)
  lo : 1/ℓ ≤ W
  hi : W ≤ 1/16
  left : 1 ≤ T
  right : T ≤ ℓ
  graph : cover A (Fintype.card C) R ℓ W T

lemma Hyp.le (D : Hyp G A L P R ℓ W T K) : P ≤ R := by
  have h := D.lower
  unfold cap at h
  linarith only [h,D.rank,Real.add_one_le_exp (4*P)]

lemma sufficient (D : Hyp G A L P R ℓ W T K) (hr : regular G L ℓ x)
    (s : LState G L) (hf : few R ℓ s) (hb : balance R ℓ x s) : bulk R ℓ T x s := by
  have h1 := ShortB50.density D.frame D.size s hf hb D.induced (D.rank.trans D.le)
    D.lo D.hi D.left D.graph hr.1
  have h2 : mass (ShortB50.modest T ℓ s) ≤ mass (light T ℓ x s) +
      mass (fun y => ¬eligible G L x y) := by
    rw [mass,mass,mass,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases he : eligible G L x v
    · simp [light,he,ind]
    rw [ind_pos he]
    exact ((Copy50.indicator _ _).2).trans (le_add_of_nonneg_left (ind_nonneg _))
  refine ⟨hf,?_⟩
  linarith only [hr.2,h1,h2,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]

theorem seen (hl : 10^36 ≤ ℓ) (hT : T ≤ ℓ) (s : LState G L)
    (hb : bulk R ℓ T x s) : Seen ℓ x s := by
  have hp : 0 < ℓ := by linarith
  have ha : 10^7 * ObserveU50.scale V ℓ ≤ (Fintype.card V:ℝ)/256 := by
    rw [ObserveU50.scale,← mul_div_assoc,div_le_div_iff₀ hp (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)),
      Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  refine (ha.trans hb.2).trans ?_
  let Y := univ.filter (eligible G L x)
  have he : mass (light T ℓ x s) = ∑ v ∈ Y, ind (ShortB50.modest T ℓ s v) := by
    rw [mass,show Y = _ from rfl,sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : eligible G L x v <;> simp [light,hv,ind]
  rw [he,sum_subtype (p:=eligible G L x) Y (by simp [Y])
    (fun v => ind (ShortB50.modest T ℓ s v))]
  refine sum_le_sum fun v _ => ?_
  by_cases h : ShortB50.modest T ℓ s v.1
  · have h' : Roots50.modest ℓ v s := le_trans h (by rw [sq]; gcongr)
    rw [ind_pos h,ind_pos h']
  rw [ind_neg h]
  exact ind_nonneg _

end BulkB50
#print axioms BulkB50.sufficient
#print axioms BulkB50.seen
