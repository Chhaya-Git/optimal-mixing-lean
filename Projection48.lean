module
public import Redraw48
public import Split45

@[expose] public section

/-! Entropy and variance of commuting redraws. Each redraw is uniform on
the states sharing its label. We allow zeros in the function and in the
transition matrix. -/
noncomputable section
open scoped Classical
open Real Finset Rare44 Fibre44 Draw44 Flags PaperB.Overlap
namespace Projection48
variable {Ω B : Type*} [Fintype Ω]
set_option maxHeartbeats 1300000

def loss (φ : ℝ → ℝ) (X : Experiment Ω) (f : Ω → ℝ) :=
  (∑ s, φ (f s)) - ∑ s, φ (expect X f s)

lemma positive (L : Ω → B) (f : Ω → ℝ) (hf : ∀ t, 0 ≤ f t) (s : Ω)
    (hs : 0 < f s) : 0 < expect (redraw L) f s := by
  apply sum_pos' (fun t _ => mul_nonneg ((redraw L).nonneg s t) (hf t))
  refine ⟨s, mem_univ s, mul_pos ?_ hs⟩
  rw [redraw_P, ind_pos rfl]; exact div_pos zero_lt_one (size_pos L s)

lemma convex_cost (p a f : Ω → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 0 ≤ f i) (hs : ∀ i, 0 < f i → 0 < a i) :
    cost (tot p a) (tot p f) ≤ ∑ i, p i * cost (a i) (f i) := by
  have hn : 0 ≤ tot p f := sum_nonneg fun i _ => mul_nonneg (hp i) (hf i)
  rcases hn.eq_or_lt with h0|h
  · have h1 (i : Ω) : p i * f i = 0 :=
      le_antisymm ((single_le_sum (f := fun j => p j * f j) (fun j _ =>
        mul_nonneg (hp j) (hf j)) (mem_univ i)).trans_eq h0.symm) (mul_nonneg (hp _) (hf _))
    rw [← h0]
    simp [cost, tot, plog, mul_sub, mul_add, ← mul_assoc, h1]
  have ht : 0 < tot p a := by
    by_contra! hc
    have h0 : tot p f ≤ 0 := by
      refine sum_nonpos fun i _ => ?_
      by_contra! hi
      have ht := pos_of_mul_pos_right hi (hp i)
      have he := pos_of_mul_pos_left hi (hf i)
      exact (not_lt_of_ge hc) (sum_pos' (fun j _ => mul_nonneg (hp j) (ha j))
        ⟨i, mem_univ i, mul_pos he (hs i ht)⟩)
    exact not_lt_of_ge h0 h
  let q := tot p f / tot p a
  have hq : 0 < q := div_pos h ht
  have test i : f i * log q + a i - a i*q ≤ cost (a i) (f i) := by
    rcases (hf i).eq_or_lt with he|hf'
    · simp [← he, cost, plog]; exact mul_nonneg (ha i) hq.le
    have he := young_log hf'.le (mul_nonneg (ha i) hq.le)
      (fun hg => mul_pos (hs i hg) hq)
    rw [log_mul (hs i hf').ne' hq.ne'] at he
    unfold cost
    linarith
  have hu := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (test i) (hp i)
  simp only [mul_sub, mul_add, ← mul_assoc, sum_sub_distrib, sum_add_distrib, ← sum_mul] at hu
  change tot p f * log q + tot p a - tot p a * q ≤ _ at hu
  rw [show tot p a*q = tot p f by unfold q; field_simp,
    show log q = log (tot p f) - log (tot p a) from log_div h.ne' ht.ne'] at hu
  exact le_trans (le_of_eq (by unfold cost plog; ring)) hu

lemma convex_sq (p a f : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    (tot p f - tot p a)^2 ≤ ∑ i, p i * (f i - a i)^2 := by
  let b := tot p f - tot p a
  have h : 0 ≤ ∑ i, p i * ((f i - a i) - b)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have he : ∑ i, p i * (f i - a i) = b := by simp [b, tot, mul_sub, sum_sub_distrib]
  simp_rw [show ∀ y : ℝ, (y - b)^2 = y^2 - y*(2*b) + b^2 by intro; ring,
    mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← mul_assoc, ← sum_mul, hs] at h
  rw [he] at h
  change b ^ 2 ≤ _
  linarith

lemma loss_eq (L : Ω → B) (φ g : ℝ → ℝ) (u : Ω → ℝ) :
    loss φ (redraw L) u =
    ∑ t, (φ (u t) - φ (expect (redraw L) u t) -
      (u t - expect (redraw L) u t) * g (expect (redraw L) u t)) := by
  let X := redraw L
  have hi : ∑ t, (u t - expect X u t) * g (expect X u t) = 0 := by
    rw [X.sum_eq]
    refine sum_eq_zero fun s _ => ?_
    have aux (t) : X.P s t * ((u t - expect X u t) * g (expect X u t)) =
        (X.P s t * u t - X.P s t * expect X u s) * g (expect X u s) := by
      by_cases h : L t = L s
      · have hh : expect X u t = expect X u s := by
          simp only [X, Draw44.expect, redraw_P, size_congr L h, h]
        rw [hh]; ring
      · have hh : X.P s t = 0 := by rw [show X = redraw L from rfl, redraw_P, ind_neg h, zero_div]
        simp [hh]
    simp_rw [aux, ← sum_mul, sum_sub_distrib, ← sum_mul, X.stochastic, one_mul]
    change (expect X u s - expect X u s) * _ = _
    ring
  rw [sum_sub_distrib, sum_sub_distrib, hi, sub_zero]
  rfl

theorem psi_loss (L : Ω → B) (u : Ω → ℝ) :
    loss plog (redraw L) u = ∑ t, cost (expect (redraw L) u t) (u t) := by
  rw [loss_eq L plog (fun b => log b + 1) u]
  exact sum_congr rfl fun t _ => by simp only [cost, plog]; ring

theorem sq_loss (L : Ω → B) (u : Ω → ℝ) :
    loss (fun a => a ^ 2) (redraw L) u =
      ∑ t, (u t - expect (redraw L) u t) ^ 2 := by
  rw [loss_eq L (fun a => a ^ 2) (fun b => 2*b) u]
  exact sum_congr rfl fun t _ => by ring

theorem ent_split (L : Ω → B) (Q X : Experiment Ω) (f : Ω → ℝ)
    (hf : ∀ t, 0 ≤ f t)
    (hl : expect (redraw L) (expect Q f) = expect X f)
    (hr : expect Q (expect (redraw L) f) = expect X f) :
    loss plog X f ≤ loss plog Q f + loss plog (redraw L) f := by
  have hd : loss plog (redraw L) (expect Q f) ≤ loss plog (redraw L) f := by
    rw [psi_loss, psi_loss, Q.sum_eq (fun t => cost (expect (redraw L) f t) (f t)), hl, ← hr]
    refine sum_le_sum fun s _ => ?_
    exact convex_cost (Q.P s) _ _ (Q.nonneg s)
      (fun i => sum_nonneg fun j _ => mul_nonneg ((redraw L).nonneg i j) (hf j))
      hf (positive L f hf)
  unfold loss at *
  rw [hl] at hd
  linarith

theorem var_split (L : Ω → B) (Q X : Experiment Ω) (f : Ω → ℝ)
    (hl : expect (redraw L) (expect Q f) = expect X f)
    (hr : expect Q (expect (redraw L) f) = expect X f) :
    loss (fun a => a ^ 2) X f ≤ loss (fun a => a ^ 2) Q f +
      loss (fun a => a ^ 2) (redraw L) f := by
  have hd : loss (fun a => a ^ 2) (redraw L) (expect Q f) ≤
      loss (fun a => a ^ 2) (redraw L) f := by
    rw [sq_loss, sq_loss, Q.sum_eq (fun t => (f t - expect (redraw L) f t)^2), hl, ← hr]
    exact sum_le_sum fun s _ => convex_sq (Q.P s) _ _ (Q.nonneg s) (Q.stochastic s)
  unfold loss at *
  rw [hl] at hd
  linarith

end Projection48
#print axioms Projection48.ent_split
#print axioms Projection48.var_split
