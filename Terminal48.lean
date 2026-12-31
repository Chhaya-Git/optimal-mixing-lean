module
public import Redraw48
public import Centre45

@[expose] public section

/-! Weighted terminal test. The first projection uses the conditional variance
estimate. The other four levels use the entropy estimate, with 1/b twice
the reciprocal of the negative log probability bound. -/
noncomputable section
open scoped Classical
open Finset Real Rare44 Redraw48
open PaperB Independent44 Cutoff45 Frame45 Rec45 Shape45
namespace Terminal48
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
  {ℓ K : ℝ} (H : Frame G L ℓ K) (x : V)

def b (ℓ : ℝ) := (exp ℓ / ℓ^10) / 2
lemma b_pos (hl : 0 < ℓ) : 0 < b ℓ := by unfold b; positivity
lemma b_twice (ℓ : ℝ) : 2 * b ℓ = exp ℓ / ℓ^10 := by unfold b; ring

def terminal (G : Network V) (L : V → Finset C) (ℓ : ℝ) (x : V)
    (s : LState G L) : Prop :=
  Frame45.short L ℓ s x ∧ ¬ Centre45.region G L ℓ x s

def first (G : Network V) (L : V → Finset C) (ℓ : ℝ) (x : V) :=
  experiment (G := G) L (S G x x x) (lim ℓ)

def walkDraw (G : Network V) (L : V → Finset C) (ℓ : ℝ) (x : V) (w : V × V) :=
  experiment (G := G) L (U G w.1 w.2 x) (lim ℓ)

def coeff (i : Fin 4 × V × V) : ℝ :=
  (setup H x).toLevels.termCoef 4 (x,x) (some i)

def walkError (F : LState G L → ℝ) : ℝ :=
  ∑ i, coeff H x i * (condEnt (walkDraw G L ℓ x i.2) F / b ℓ)

def price (ℓ : ℝ) : ℝ :=
  2 * exp (-ℓ / 10^6) +
    (∑ k ∈ range 4, (exp ℓ / (2 * (Size45.D ℓ:ℝ))) ^ k) * (exp (-b ℓ) / b ℓ)

lemma coeff_nonneg (i : Fin 4 × V × V) : 0 ≤ coeff H x i :=
  (setup H x).toLevels.termCoef_nonneg 4 (x,x) _

lemma coeff_sum :
    ∑ i, coeff H x i ≤ ∑ k ∈ range 4, (exp ℓ / (2 * (Size45.D ℓ:ℝ))) ^ k := by
  let Lv := (setup H x).toLevels
  have hc := Lv.terminal_family_coef 4 (exp ℓ) (exp_pos ℓ).le
    ((setup H x).card_C_le (exp ℓ) H.deg) (x,x)
  rw [Fintype.sum_option] at hc
  change 1 + (∑ i, coeff H x i) ≤ 1 + _ at hc
  exact le_of_add_le_add_left hc

def event (i : Fin 4 × V × V) (s : LState G L) : Prop :=
  (setup H x).toLevels.termEv 4 s (setup H x).short (x,x) (some i)

lemma rare (i : Fin 4 × V × V) (s : LState G L) :
    (walkDraw G L ℓ x i.2).hit (event H x i) s ≤ exp (-(2 * b ℓ)) := by
  rw [b_twice]
  have hk : 5 - i.1.val = (⟨3 - i.1.val, by omega⟩ : Fin 4).val + 2 := by
    show 5 - i.1.val = 3 - i.1.val + 2
    omega
  have h := tests H x ⟨3 - i.1.val, by omega⟩ i.2 s
  rw [← hk] at h
  exact h

def passEvent (G : Network V) (L : V → Finset C) (ℓ : ℝ) (x : V)
    (s : LState G L) : Prop :=
  Frame45.short L ℓ s x ∧ EndPass L ℓ (S G x x x) s x

lemma cover (s : LState G L) :
    ind (terminal G L ℓ x s) ≤ ind (passEvent G L ℓ x s) +
      ∑ i, coeff H x i * ind (event H x i s) := by
  let St := setup H x
  let Lv := St.toLevels
  have h := Lv.terminal_family 4 s St.short (x,x)
  rw [Fintype.sum_option] at h
  have ht : Lv.termCoef 4 (x,x) none = 1 := rfl
  rw [ht, one_mul] at h
  refine le_trans ?_ h
  by_cases h₀ : terminal G L ℓ x s
  · have h₁ : St.short s (x,x) ∧ ¬ Lv.T s (4+1) (x,x) :=
      ⟨h₀.1, fun h5 => h₀.2 ⟨5, by norm_num, le_refl _, h5⟩⟩
    rw [ind_pos h₀, ind_pos h₁]
  · rw [ind_neg h₀]; exact ind_nonneg _

lemma sum_cover (F : LState G L → ℝ) :
    part F (terminal G L ℓ x) ≤ part F (passEvent G L ℓ x) +
      ∑ i, coeff H x i * part F (event H x i) := by
  refine le_trans (sum_le_sum (s := univ) fun s _ =>
    mul_le_mul_of_nonneg_left (cover H x s) (sq_nonneg (F s))) ?_
  simp only [mul_add, sum_add_distrib, part, add_le_add_iff_left, mul_sum]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun s _ => by ring)

theorem bound (F : LState G L → ℝ) :
    part F (terminal G L ℓ x) ≤
      price ℓ * normSq F + 2 * condVar (first G L ℓ x) F + walkError H x F := by
  have hp := b_pos H.pos
  have ht := variance_bound F (first G L ℓ x) (passEvent G L ℓ x)
    (exp_pos (-ℓ / 10^6)).le (Terminal45.end_hit x)
  have hw := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (entropy_bound F _ _ hp (rare H x i)) (coeff_nonneg H x i)
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hw
  have h₁ := mul_le_mul_of_nonneg_right (coeff_sum H x)
    (mul_nonneg (div_nonneg (exp_pos (-b ℓ)).le hp.le) (normSq_nn F))
  have h₂ := (sum_cover H x F).trans (add_le_add ht hw)
  unfold walkError price
  linarith only [h₁, h₂]

end Terminal48
#print axioms Terminal48.coeff_sum
#print axioms Terminal48.bound
