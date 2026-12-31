module
public import Compose44

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Steps44: numerical margins of the iteration at the end of `Sweep.tex`

`(v₀,…,v₄) = (3.345, 2.67, 1.91, 1.31, 0.97)`, `z(v) = e^{-v/2}/2`.

* `exp_le_taylor`, `exp_le_sq` : `e^y ≤ T(y)` for `0 ≤ y ≤ 1` (degree-7 Taylor polynomial plus the
                                 `Real.exp_bound` remainder), hence `e^x ≤ T(x/2)²` for `0 ≤ x ≤ 2`.
* `step0` … `step3`            : `e^{v_j/2}/2 ≤ c_j < v_{j+1}` with
                                 `c = (2.663, 1.9001, 1.3, 0.963)`.
* `z_v0`, `z_v4`               : `z(3.345) ≥ 0.0938 > 0.093`, `z(0.97) ≥ 0.3075 > 0.307`.
* `ell_rhs_lt`                 : quantitative step, abstract form.
* `ell_rhs_lt_step`            : for `j = 0,…,3`: if `b/ℓ ≥ z(v_j) - 10⁻⁵`,
                                 `(1+a)²/(1-δ)² ≤ 1 + 10⁻⁴` and `ℓ·(remaining terms) ≤ 10⁻⁴`,
                                 then `ℓ · RHS(avg_sq_norm) < v_{j+1}`.
* `avg_sq_norm_step`           : the same applied to the conclusion of `Compose44.avg_sq_norm`.
-/

noncomputable section
open Finset Real

namespace Steps44

/-- The sequence `v`. -/
def v : Fin 5 → ℝ := ![3.345, 2.67, 1.91, 1.31, 0.97]

/-- `z(v) = e^{-v/2}/2`. -/
def z (x : ℝ) : ℝ := exp (-x / 2) / 2

/-- Degree-7 Taylor polynomial of `exp` plus the `Real.exp_bound` remainder for `n = 8`. -/
def T (y : ℝ) : ℝ :=
  1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040 +
    y ^ 8 * (9 / (40320 * 8))

lemma exp_le_taylor {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : exp y ≤ T y := by
  have h := Real.exp_bound (x := y) (by rw [abs_of_nonneg h0]; exact h1) (n := 8) (by norm_num)
  rw [abs_of_nonneg h0] at h
  have h2 := (abs_le.mp h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  unfold T
  linarith

lemma exp_le_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2) : exp x ≤ T (x / 2) ^ 2 := by
  have h : exp x = exp (x / 2) ^ 2 := by rw [sq, ← exp_add]; ring_nf
  rw [h]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_le_taylor (by linarith) (by linarith)) 2

/-- `e^{v/2}/2 ≤ c` from a check of `T(v/4)² ≤ 2c`. -/
lemma half_exp_le {x c : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 4) (hc : T (x / 4) ^ 2 ≤ 2 * c) :
    exp (x / 2) / 2 ≤ c := by
  have := exp_le_sq (x := x / 2) (by linarith) (by linarith)
  rw [show x / 2 / 2 = x / 4 by ring] at this
  linarith

lemma step0 : exp (v 0 / 2) / 2 ≤ 2.663 ∧ (2.663 : ℝ) < v 1 := by
  refine ⟨half_exp_le (by norm_num [v]) (by norm_num [v]) ?_, by norm_num [v]⟩
  norm_num [v, T]

lemma step1 : exp (v 1 / 2) / 2 ≤ 1.9001 ∧ (1.9001 : ℝ) < v 2 := by
  refine ⟨half_exp_le (by norm_num [v]) (by norm_num [v]) ?_, by norm_num [v]⟩
  norm_num [v, T]

lemma step2 : exp (v 2 / 2) / 2 ≤ 1.3 ∧ (1.3 : ℝ) < v 3 := by
  refine ⟨half_exp_le (by norm_num [v]) (by norm_num [v]) ?_, by norm_num [v]⟩
  norm_num [v, T]

lemma step3 : exp (v 3 / 2) / 2 ≤ 0.963 ∧ (0.963 : ℝ) < v 4 := by
  refine ⟨half_exp_le (by norm_num [v]) (by norm_num [v]) ?_, by norm_num [v]⟩
  norm_num [v, T]

/-- `z(x) = 1 / (4 · (e^{x/2}/2))`. -/
lemma z_eq (x : ℝ) : z x = 1 / (4 * (exp (x / 2) / 2)) := by
  unfold z
  rw [show -x / 2 = -(x / 2) by ring, exp_neg]
  field_simp
  ring

/-- A bound `e^{x/2}/2 ≤ c` gives `z(x) ≥ 1/(4c)`. -/
lemma z_ge {x c : ℝ} (h : exp (x / 2) / 2 ≤ c) : 1 / (4 * c) ≤ z x := by
  rw [z_eq]
  have hp : 0 < exp (x / 2) / 2 := by positivity
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma z_v0 : (0.0938 : ℝ) ≤ z (v 0) ∧ (0.093 : ℝ) < z (v 0) := by
  have h : exp (v 0 / 2) / 2 ≤ 2.663 := step0.1
  have := z_ge h
  constructor <;> norm_num at this ⊢ <;> linarith

lemma z_v4 : (0.3075 : ℝ) ≤ z (v 4) ∧ (0.307 : ℝ) < z (v 4) := by
  have h : exp (v 4 / 2) / 2 ≤ 1.6255 / 2 := by
    refine half_exp_le (by norm_num [v]) (by norm_num [v]) ?_
    norm_num [v, T]
  have := z_ge h
  constructor <;> norm_num at this ⊢ <;> linarith

/-- The constants `c_j`. -/
def c : Fin 4 → ℝ := ![2.663, 1.9001, 1.3, 0.963]

/-- All four steps: `e^{v_j/2}/2 ≤ c_j < v_{j+1}`, i.e. `1/(4 z(v_j)) < v_{j+1}` with room. -/
lemma step (j : Fin 4) : exp (v j.castSucc / 2) / 2 ≤ c j ∧ c j < v j.succ := by
  fin_cases j
  exacts [step0, step1, step2, step3]

/-- The strict inequalities `1/(4 z(v_j)) < v_{j+1}` of the paper. -/
lemma step_z (j : Fin 4) : 1 / (4 * z (v j.castSucc)) < v j.succ := by
  have hp : 0 < exp (v j.castSucc / 2) / 2 := by positivity
  have e : 1 / (4 * (1 / (4 * (exp (v j.castSucc / 2) / 2)))) = exp (v j.castSucc / 2) / 2 := by
    field_simp
  rw [z_eq, e]
  have := step j
  linarith

/-- The numerical side conditions for `j = 0,…,3`. -/
lemma step_side (j : Fin 4) :
    0 < c j ∧ 4 * c j / 100000 < 1 ∧ 9 / 100 ≤ 1 / (4 * c j) - 1 / 100000 ∧
      (1 + 1 / 10000) * c j / (1 - 4 * c j / 100000) + 1 / 10000 < v j.succ := by
  fin_cases j <;> norm_num [c, v]

/-- **Quantitative step, abstract form.** -/
lemma ell_rhs_lt {ℓ a b δ E x c w : ℝ} (hl : 0 < ℓ) (hδ : δ < 1)
    (hc : exp (x / 2) / 2 ≤ c) (hc0 : 0 < c) (hc1 : 4 * c / 100000 < 1)
    (hb : z x - 1 / 100000 ≤ b / ℓ) (hQ : (1 + a) ^ 2 / (1 - δ) ^ 2 ≤ 1 + 1 / 10000)
    (hE : ℓ * E ≤ 1 / 10000) (hw : (1 + 1 / 10000) * c / (1 - 4 * c / 100000) + 1 / 10000 < w) :
    ℓ * ((1 + a) ^ 2 / (4 * b * (1 - δ) ^ 2) + E) < w := by
  have hz := z_ge hc
  have hd : 0 < 1 - 4 * c / 100000 := by linarith
  have hδ1 : (1 - δ) ≠ 0 := by intro h; linarith
  have e1 : (1 - 4 * c / 100000) / (4 * c) = 1 / (4 * c) - 1 / 100000 := by field_simp
  have hβ0 : (1 - 4 * c / 100000) / (4 * c) ≤ b / ℓ := by linarith
  have hβp : 0 < b / ℓ := lt_of_lt_of_le (by positivity) hβ0
  have hbb : b = b / ℓ * ℓ := (div_mul_cancel₀ _ hl.ne').symm
  have key : ℓ * ((1 + a) ^ 2 / (4 * b * (1 - δ) ^ 2)) =
      ((1 + a) ^ 2 / (1 - δ) ^ 2) / (4 * (b / ℓ)) := by
    rw [hbb]
    have : b / ℓ ≠ 0 := hβp.ne'
    field_simp
  have h1 : ((1 + a) ^ 2 / (1 - δ) ^ 2) / (4 * (b / ℓ)) ≤ (1 + 1 / 10000) / (4 * (b / ℓ)) :=
    div_le_div_of_nonneg_right hQ (by positivity)
  have h2 : (1 + 1 / 10000) / (4 * (b / ℓ)) ≤
      (1 + 1 / 10000) / (4 * ((1 - 4 * c / 100000) / (4 * c))) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h3 : (1 + 1 / 10000) / (4 * ((1 - 4 * c / 100000) / (4 * c))) =
      (1 + 1 / 10000) * c / (1 - 4 * c / 100000) := by
    field_simp
  rw [mul_add, key]
  linarith

/-- **Quantitative step** for `j = 0,…,3`, in the shape of the right-hand side of
`Compose44.avg_sq_norm`. -/
theorem ell_rhs_lt_step (j : Fin 4) {ℓ a b δ E : ℝ} (hl : 0 < ℓ) (hδ : δ < 1)
    (hb : z (v j.castSucc) - 1 / 100000 ≤ b / ℓ)
    (hQ : (1 + a) ^ 2 / (1 - δ) ^ 2 ≤ 1 + 1 / 10000) (hE : ℓ * E ≤ 1 / 10000) :
    ℓ * ((1 + a) ^ 2 / (4 * b * (1 - δ) ^ 2) + E) < v j.succ := by
  obtain ⟨h0, h1, -, h3⟩ := step_side j
  exact ell_rhs_lt hl hδ (step j).1 h0 h1 hb hQ hE h3

/-- Under `b/ℓ ≥ z(v_j) - 10⁻⁵` we have `0.09 ℓ ≤ b`, the threshold of `avg_sq_norm`. -/
lemma b_ge_009 (j : Fin 4) {ℓ b : ℝ} (hl : 0 < ℓ) (hb : z (v j.castSucc) - 1 / 100000 ≤ b / ℓ) :
    9 / 100 * ℓ ≤ b := by
  obtain ⟨h0, -, h2, -⟩ := step_side j
  have hz := z_ge (step j).1
  have : 9 / 100 ≤ b / ℓ := by linarith
  rwa [le_div_iff₀ hl] at this

/-- Under `b/ℓ ≥ z(v_4) - 10⁻⁵` we have `0.306 ℓ ≤ b`, the threshold of `avg_030`. -/
lemma b_ge_0306 {ℓ b : ℝ} (hl : 0 < ℓ) (hb : z (v 4) - 1 / 100000 ≤ b / ℓ) :
    306 / 1000 * ℓ ≤ b := by
  have := z_v4.1
  have : 306 / 1000 ≤ b / ℓ := by linarith
  rwa [le_div_iff₀ hl] at this

end Steps44

/-! ### Link to `Compose44` -/

namespace Steps44
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg Experiment)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C} {m : ℕ}
  {A : Finset V} {g : V}
  {J : Type*} [Fintype J] {Ωc : J → Type*} [∀ j, Fintype (Ωc j)] {Θ : Type*} [Fintype Θ]
  {μ : ∀ j, Ωc j → ℝ} {h : ∀ j, Ωc j → C → ℝ} {ρ d s₂ R B a e N : ℝ}
  {ν : (∀ j, Ωc j) → Θ → ℝ} {s : (∀ j, Ωc j) × Θ → LState G L}
  {T : (∀ j, Ωc j) × Θ → Finset C} {k : ℕ} {p b ℓ : ℝ}

variable (hA : Indep G A) (hAg : A ⊆ G.nb g) (H : CapHyp μ h ρ d s₂ R B a e N)
  (hν0 : ∀ ω θ, 0 ≤ ν ω θ) (hν1 : ∀ ω, ∑ θ, ν ω θ = 1)
  (hT : ∀ w i, Xm L m A (s w) g i = if i ∈ T w then Xp h w.1 i else 0)
  (hdel : ∑ w, jointP μ ν w * ind (k < (univ \ T w).card) ≤ p)
  (hbcap : b ≤ capLow (Fintype.card C) R ρ B e a k)
include hA hAg H hν0 hν1 hT hdel hbcap

/-- **The step `v_j → v_{j+1}` for the averaged output law.**  For `j = 0,…,3`, under the
hypotheses of `Compose44.avg_sq_norm` except `0.09 ℓ ≤ b`, which is replaced by
`b/ℓ ≥ z(v_j) - 10⁻⁵`, and with `(1+a)²/(1-δ)² ≤ 1 + 10⁻⁴` and `ℓ · (remaining terms) ≤ 10⁻⁴`,
the averaged output vector satisfies `ℓ · ∑ p_i² < v_{j+1}`. -/
theorem avg_sq_norm_step (j : Fin 4) (M : ℕ) (out : (∀ j, Ωc j) × Θ → LState G L → C → ℝ)
    (hnn : ∀ w t i, 0 ≤ out w t i) (hsum : ∀ w t, ∑ i, out w t i = 1)
    (hunif : ∀ w t, M ≤ (act L t g).card → ∀ i,
      out w t i = ind (i ∈ act L t g) / ((act L t g).card : ℝ))
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hl : 0 < ℓ) (hM : (M : ℝ) ≤ 1 / 100 * ℓ)
    (hb : z (v j.castSucc) - 1 / 100000 ≤ b / ℓ)
    (hQ : (1 + a) ^ 2 / (1 - δ) ^ 2 ≤ 1 + 1 / 10000)
    (hE : ℓ * (2 * (exp (-(δ ^ 2 * b / 4)) + exp (-ℓ / 10 ^ 6)) +
        (exp (-(e ^ 2 / (8 * N * a ^ 2))) + p)) ≤ 1 / 10000) :
    ℓ * ∑ i, (∑ w, jointP μ ν w *
        Draw44.expect (experiment L A m) (fun t => out w t i) (s w)) ^ 2 < v j.succ := by
  have h := avg_sq_norm hA hAg H hν0 hν1 hT hdel hbcap M out hnn hsum hunif hδ0 hδ hl hM
    (b_ge_009 j hl hb)
  have h2 := ell_rhs_lt_step j hl hδ hb hQ hE
  have h3 := mul_le_mul_of_nonneg_left h hl.le
  rw [add_assoc] at h3
  linarith

/-- **Terminal case** `v_4 = 0.97`: `b/ℓ ≥ z(v_4) - 10⁻⁵` gives the hypothesis `0.306 ℓ ≤ b` of
`Compose44.avg_030`, hence its conclusion. -/
theorem avg_030_terminal (hl : 0 < ℓ) (hb : z (v 4) - 1 / 100000 ≤ b / ℓ) :
    ∑ w, jointP μ ν w *
        (experiment L A m).hit (fun t => ((act L t g).card : ℝ) ≤ 30 / 100 * ℓ) (s w) ≤
      exp (-ℓ / 10 ^ 6) + (exp (-(e ^ 2 / (8 * N * a ^ 2))) + p) :=
  avg_030 hA hAg H hν0 hν1 hT hdel hbcap hl.le (b_ge_0306 hl hb)

end Steps44

#print axioms Steps44.exp_le_taylor
#print axioms Steps44.step
#print axioms Steps44.step_z
#print axioms Steps44.z_v0
#print axioms Steps44.z_v4
#print axioms Steps44.ell_rhs_lt
#print axioms Steps44.ell_rhs_lt_step
#print axioms Steps44.avg_sq_norm_step
#print axioms Steps44.avg_030_terminal
