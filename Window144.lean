module
public import Defs144
public import Precision141

@[expose] public section

/-! An estimate uniform over degrees and over all palettes in the lower-bound window. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags Flags.Secant Results110
variable {V : Type} [Fintype V] {G : Network V} {q d : ℕ} {K : ℝ}

open ScopeH50 EnsembleY50 Filter

theorem fit144 {ℓ A : ℝ} (hl : 10^36 ≤ ℓ) (ha : 4*(A+1) ≤ ℓ) :
    ℓ/2 ≤ ℓ-2*log ℓ-A-1 := by
  linarith only [log_small141 hl,ha,hl]

theorem scale144 {n : ℕ} (hl : 10^36 ≤ log (d:ℝ)) (hn : (d:ℝ)^6 * log d ≤ n) :
    Data n d (log d) ∧ 2*10^10*(d:ℝ)^2 ≤ n := by
  have hp : 0 < (d:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hl
    norm_num at hl
  have hd : 1 ≤ (d:ℝ) := (one_le_exp_iff.mpr (by linarith only [hl] : 0 ≤ log (d:ℝ))).trans_eq
    (exp_log hp)
  have hx : 2*10^10*(d:ℝ)^2 ≤ n := by
    rw [mul_comm]
    exact (mul_le_mul (pow_le_pow_right₀ hd (by decide : 2 ≤ 6))
      (by linarith only [hl] : (2:ℝ)*10^10 ≤ log (d:ℝ)) (by norm_num) (by positivity)).trans hn
  exact ⟨⟨hl,exp_log hp,by linarith only [hx,sq_nonneg (d:ℝ)]⟩,hx⟩

theorem small144 {n : ℕ} {ℓ ε : ℝ} (D : Data n d ℓ) (he : 0 < ε)
    (hn : (1/ε)^2 ≤ (n:ℝ)) : exp (-ScopeH50.size n d ℓ) ≤ ε := by
  have hp : 0 < (n:ℝ) := D.hn
  have hd := D.hd
  have hy : (1/ε)*d ≤ (n:ℝ) := by
    apply (sq_le_sq₀ (by positivity) hp.le).mp
    rw [mul_pow,sq (n:ℝ)]
    exact mul_le_mul hn D.graph (by positivity) hp.le
  have hb : 1/ε ≤ ScopeH50.size n d ℓ := by
    refine le_trans ?_ D.small
    rw [scale,le_div_iff₀ hd]
    exact hy.trans (le_mul_of_one_le_right hp.le (by linarith only [D.hl]))
  rw [exp_neg,←one_div,div_le_iff₀ (exp_pos _),mul_comm]
  exact (div_le_iff₀ he).mp (hb.trans (by linarith only [add_one_le_exp (ScopeH50.size n d ℓ)]))

theorem combine144 {P U R : Network V → Prop} {ε : ℝ}
    (h : 1-ε/2 ≤ uniform d P) (hu : uniform d (fun G => ¬U G) ≤ ε/2)
    (hf : ∀ G, P G → U G → R G) : 1-ε ≤ uniform d R := by
  have hh := UnionH50.two (Q:=P) (A:=R) (B:=fun G => ¬U G) d
    (fun G hG => or_iff_not_imp_right.mpr (fun h' => hf G hG (not_not.mp h')))
  linarith only [hh,h,hu]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.fit144
#print axioms PaperB.Overlap107.scale144
#print axioms PaperB.Overlap107.small144
#print axioms PaperB.Overlap107.combine144
