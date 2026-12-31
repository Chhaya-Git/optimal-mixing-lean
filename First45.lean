module
public import Cutoff45
public import Mask45

@[expose] public section

/-! # First45: the deterministic initial cap

At the first step there is no preliminary randomness: the miss probabilities at the root are
`∏_{y ∈ A} (1 - vec y i)`.  When every `y ∈ A` has an actual list of size at least `0.30 ℓ`
no site is skipped, each `vec y` is uniform on its list, and the cap window applies with a
single (trivial) outcome per child.  The tail bound is `< 1`, so the cap holds. -/

noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Marked44 Root44 Clipped44
open Rare44 (ind)
open Compose44 Window44
open Steps44 (v)

set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace First45
open Predict44 Cutoff45 Mask45

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  (L : V → Finset C) (ℓ : ℝ) {A : Finset V} {K r R B a : ℝ} {k : ℕ}

/-- A non-skipped `vec` is the uniform output. -/
lemma vec_output (s : LState G L) (y : V) (hy : lim ℓ ≤ (act L s y).card) (i : C) :
    vec L (lim ℓ) s y i = output L ℓ s y i := by
  rw [redraw L ℓ s y hy, vec, if_neg (show ¬skip L (lim ℓ) s y from not_lt.mpr hy)]

lemma vec_sq (s : LState G L) (y : V) (hy : lim ℓ ≤ (act L s y).card) :
    ∑ i, vec L (lim ℓ) s y i ^ 2 = 1 / ((act L s y).card : ℝ) := by
  simp only [vec_output L ℓ s y hy, output]
  rw [Draw44.unif_sq,
    eff_of_not_skip L (lim ℓ) (show ¬skip L (lim ℓ) s y from not_lt.mpr hy)]

theorem first (H : Window (Fintype.card C) ℓ K r R B a k 0) (s : LState G L)
    (hn : (A.card : ℝ) ≤ exp ℓ)
    (hbig : ∀ j ∈ A, 30 / 100 * ℓ ≤ ((act L s j).card : ℝ))
    (T : Finset C) (hk : (univ \ T).card ≤ k) :
    Cap (fun i => ∏ y : ↥A, (1 - vec L (lim ℓ) s y.1 i)) T a (cut C R ℓ B a k) := by
  have hl := H.pos
  have hlim : ∀ y : ↥A, lim ℓ ≤ (act L s y.1).card := fun y =>
    active.mpr (by linarith [hbig y.1 y.2])
  have hcard : ∀ y : ↥A, 1 / ((act L s y.1).card : ℝ) ≤ (10 / 3) / ℓ := fun y => by
    have h := hbig y.1 y.2
    rw [div_le_div_iff₀ (by linarith) hl]
    linarith
  let μ : ∀ _ : ↥A, Unit → ℝ := fun _ _ => 1
  let h : ∀ _ : ↥A, Unit → C → ℝ := fun y _ i => vec L (lim ℓ) s y.1 i
  have E : Trials μ h ℓ 0 := by
    refine ⟨fun _ _ => zero_le_one, fun _ => by simp [μ], ?_, ?_, ?_, ?_, ?_⟩
    · intro y _ c
      show 0 ≤ vec L (lim ℓ) s y.1 c
      rw [vec_output L ℓ s y.1 (hlim y)]
      exact nn L ℓ s y.1 c
    · intro y _ c
      show vec L (lim ℓ) s y.1 c ≤ 100 / ℓ
      rw [vec, if_neg (show ¬skip L (lim ℓ) s y.1 from not_lt.mpr (hlim y))]
      have hpos : (0 : ℝ) < (act L s y.1).card := by linarith [hbig y.1 y.2]
      calc
        _ ≤ 1 / ((act L s y.1).card : ℝ) := by
          apply div_le_div_of_nonneg_right _ hpos.le
          unfold ind; split_ifs <;> norm_num
        _ ≤ (10 / 3) / ℓ := hcard y
        _ ≤ 100 / ℓ := div_le_div_of_nonneg_right (by norm_num) hl.le
    · intro y _
      show ∑ c, vec L (lim ℓ) s y.1 c ≤ 1
      simp only [vec_output L ℓ s y.1 (hlim y), total, le_refl]
    · simpa using hn
    · have hpm : ∀ (y : ↥A) c, pm μ h y c = vec L (lim ℓ) s y.1 c := fun y c => by
        simp [pm, μ, h]
      simp only [hpm]
      rw [Finset.sum_comm]
      simp only [vec_sq L ℓ s _ (hlim _)]
      calc
        _ ≤ ∑ _y : ↥A, (10 / 3) / ℓ := sum_le_sum fun y _ => hcard y
        _ = (A.card : ℝ) * ((10 / 3) / ℓ) := by simp
        _ ≤ exp ℓ * ((10 / 3) / ℓ) := mul_le_mul_of_nonneg_right hn (by positivity)
        _ ≤ v 0 * exp ℓ / ℓ := by
          rw [mul_div_assoc', mul_comm (exp ℓ)]
          apply div_le_div_of_nonneg_right _ hl.le
          apply mul_le_mul_of_nonneg_right _ (exp_pos ℓ).le
          simp [v]; norm_num
  have tail := (window_cap H E).tail k
  set ω : ∀ _ : ↥A, Unit := fun _ => ()
  have hω : ∀ ω' : (∀ _ : ↥A, Unit), ω' = ω := fun _ => funext fun _ => rfl
  have tail := le_trans (Finset.single_le_sum
    (f := fun ω' => prodP μ ω' * ind (capBad h a (capLow (Fintype.card C) R (100 / ℓ) B 1 a k) k ω'))
    (fun ω' _ => mul_nonneg (prodP_nonneg μ (fun _ _ => zero_le_one) ω') (Rare44.ind_nonneg _))
    (mem_univ ω)) tail
  have hp : prodP μ ω = 1 := by simp [prodP, μ]
  simp only [hp, one_mul] at tail
  have ha := H.small.1
  have hlt : exp (-((1 : ℝ) ^ 2 / (8 * exp ℓ * a ^ 2))) < 1 :=
    (exp_lt_exp.mpr (neg_lt_zero.mpr (by positivity))).trans_eq exp_zero
  have hgood : ¬ capBad h a (capLow (Fintype.card C) R (100 / ℓ) B 1 a k) k ω := by
    intro hb
    rw [Rare44.ind_pos hb] at tail
    linarith
  by_contra bad
  exact hgood ⟨T, subset_univ _, hk, bad⟩

end First45

#print axioms First45.vec_output
#print axioms First45.vec_sq
#print axioms First45.first
