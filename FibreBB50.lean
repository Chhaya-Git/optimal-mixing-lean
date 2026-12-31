module
public import TargetBB50

@[expose] public section

/-! The deterministic connectivity theorem and the numerical choice of the closure threshold. -/
noncomputable section
open scoped Classical
open Finset Real PaperB RangeF50 ScopeH50 PartialZ50 ActiveZ50 WindowZ50 HypBA50 PlanBA50
open Flags.Secant.Adaptive Relation
namespace FibreBB50
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C]
  {G : Network V} {x y : V} {S T W U X Y Z : Finset V} {A B : Finset C}
  {σ : V → C} {L c f : V → Finset C} {i j : C} {d n k q m : ℕ}
  {ℓ r R M : ℝ} {s t a : G.State C} {h : ℕ}
open TargetBB50 RegimeF50

variable {J : ℕ} {K : ℝ}

theorem connect (H : Conditions G C d ℓ) (small : Small G C)
    (hc : sparseClosed G.nb h Uᶜ) (hh : h+4 ≤ threshold ℓ)
    (hs : (Uᶜ.card:ℝ) ≤ Fintype.card V * DensityM50.fraction d ℓ)
    (s t : G.State C) (he : G.pin U s = G.pin U t) :
    ReflTransGen (G.move U) s t := by
  obtain ⟨_,_,ha,ht,hf⟩ := TargetBB50.target H hc hh hs small s
  exact RouteBB50.join H hc hh ha ht hf he

variable (H : Regime n d q m J ℓ K)
include H

lemma choice : 2*ChoicesM50.threshold ℓ + 4 ≤ threshold ℓ := by
  have hp := H.range.data.hℓ
  have ht : 10000 ≤ log ℓ := by
    linarith only [PresetF50.first H.pos H.large,PresetF50.hr']
  have hu : 0 < log ℓ := by linarith
  have hs : (ChoicesM50.threshold ℓ:ℝ) < 2*ℓ/log ℓ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hh : 2*ℓ/log ℓ ≤ ℓ/5000 :=
    (div_le_iff₀ hu).mpr (by linarith only [mul_le_mul_of_nonneg_left ht hp.le])
  apply Nat.le_floor
  push_cast
  linarith only [hs,hh,H.min]

lemma budget (hs : k ≤ 2*m*(J-1)) : (k:ℝ) ≤ n * DensityM50.fraction d ℓ := by
  have he : 2*m*(J-1) ≤ 4*m*(J-1) := by gcongr;norm_num
  exact (Nat.cast_le.mpr (hs.trans he)).trans H.budget

omit H in
theorem fibre (H : Regime (Fintype.card V) d (Fintype.card C) m J ℓ K)
    (P : Conditions G C d ℓ) (small : Small G C)
    (hh : h+4 ≤ threshold ℓ)
    (U : Finset V) (hc : sparseClosed G.nb h Uᶜ) (hs : Uᶜ.card ≤ 2*m*(J-1))
    (s t : G.State C) (he : G.pin U s = G.pin U t) :
    ReflTransGen (G.move U) s t :=
  connect P small hc hh (budget H hs) s t he

end FibreBB50
#print axioms FibreBB50.connect
#print axioms FibreBB50.choice
#print axioms FibreBB50.fibre
