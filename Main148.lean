module
public import Core148
public import Forbidden148
public import Markov148

@[expose] public section

/-! The below-band component input can be restricted to nonnegative annealed rate. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}

theorem few148 (hd : 0 < d) (hq : 2 ≤ q) {r : ℝ} (hr : allRate148 d q < r) :
    likely137 d (fun n G => number148 (fun k H (f : Fin k → Fin q) => H.proper f) n G <
      exp ((n:ℝ)*r)) :=
  markov148 (fun k H (f : Fin k → Fin q) => H.proper f) hd (all_decay148 hd hq hr)

theorem no148 (hd : 0 < d) (hq : 2 ≤ q) (hr : allRate148 d q < 0) :
    likely137 d (fun _ G => ¬ feasible140 G q) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub (infeasible148 hd hq hr)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [graphs_exist138 hd] with n hn
  exact (complement135 d _ hn).symm

def reduced148 (d n : ℕ) (G : Network (Fin n)) : Prop :=
  ∀ q, smallPalette140 d q → 0 ≤ allRate148 d q → (d:ℝ) ≤ (2*(q:ℝ)-1)*log q →
    feasible140 G q → components140 G q

theorem reduction148 (hl : 10^36 ≤ log (d:ℝ)) (h : likely137 d (reduced148 d)) :
    likely137 d (below140 d) := by
  have hd : 0 < d := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,log_zero] at hl
    norm_num at hl
  let S := (range (d+1)).filter fun q => 2 ≤ q ∧ allRate148 d q < 0
  apply (h.all S (fun q _ G => ¬ feasible140 G q) (fun _ hu =>
    no148 hd (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2)).mono
  refine Eventually.of_forall fun n G hG q hq hf => ?_
  rcases lt_or_ge (allRate148 d q) 0 with hm|hm
  · have hu : (q:ℝ) ≤ d := hq.2.trans (div_le_self (Nat.cast_nonneg _)
      (by linarith only [hl,log_small141 hl,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]))
    have hv : q ≤ d := by exact_mod_cast hu
    exact (hG.2 q (mem_filter.mpr ⟨mem_range.mpr (by omega),hq.1,hm⟩) hf).elim
  · have hp : (2:ℝ) ≤ q := by exact_mod_cast hq.1
    have hh := sub_nonneg.mp (hm.trans (rate_bound148 hq.1))
    apply hG.1 q hq hm _ hf
    rw [mul_comm]
    exact (div_le_iff₀ (by linarith : 0 < 2*(q:ℝ)-1)).mp hh

theorem smaller148 (ha : 0 ≤ A) (hδ : 0 < δ)
    (hjs : ∀ᶠ d : ℕ in atTop, likely137 d (reduced148 d)) :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      ∀ γ : ℝ, 0 < γ → likely137 d
        (fun n G => paper147 A δ γ d a b n G ∧ full140 d a b n G) := by
  apply smaller147 ha hδ
  filter_upwards [hjs,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (10^36:ℝ))] with d hj hl
  exact reduction148 hl hj

end PaperB.Overlap107
#print axioms PaperB.Overlap107.few148
#print axioms PaperB.Overlap107.no148
#print axioms PaperB.Overlap107.reduction148
#print axioms PaperB.Overlap107.smaller148
