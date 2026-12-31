module
public import Penalty87
public import Bound86

@[expose] public section

noncomputable section
namespace PaperB.Penalty87
open Finset Real PaperB.Draw84
variable {α : Type*} [Fintype α] [DecidableEq α]

def scaleD (d Q : ℕ) := (d:ℝ)*(1-1/(Q:ℝ))^(d-1)
def stepCost (d Q : ℕ) := (1-1/(Q:ℝ))^d*(1+10*(scaleD d Q / Q))
def slope (d Q k : ℕ) := scaleD d Q *
  (cover (1/((Q:ℝ)-1)) (d-1) (k-1) / cover (1/(Q:ℝ)) d k)
def charge (v u : α → ℝ) (d : ℕ) (R : Finset α) :=
  (1-exp (-1)) * ∑ i ∈ R, (d:ℝ)*u i*(1-v i)^(d-1)

private theorem pos_total [Nonempty α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (d : ℕ) (h : 0 < mixed (∑ i, w i) (List.replicate d w) univ) :
    0 < ∑ i, w i := by
  by_contra! bad
  have hz (i : α) : w i = 0 := le_antisymm
    ((single_le_sum (s := univ) (f := w) (fun j _ => hw j) (mem_univ i)).trans bad) (hw i)
  have hz' (n : ℕ) : mixed (∑ i, w i) (List.replicate n w) univ = 0 := by
    induction n with
    | zero => simp [mixed, univ_nonempty.ne_empty]
    | succ n ih =>
      rw [List.replicate_succ, mixed, ih, mul_zero, zero_add]
      exact sum_eq_zero (fun i _ => by rw [hz i, zero_mul])
  rw [hz' d] at h
  exact lt_irrefl 0 h

/-- A finite bound for a row of the pairing table. R is the original
set of required labels. K is any nonempty subset retained for coverage.
The penalty still counts all labels in R. -/
theorem raw_row_log (v u : α → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i)
    (hs : ∑ i, v i = 1) (R K : Finset α) (hK : K ⊆ R) (hne : K.Nonempty)
    {d Q : ℕ} (hkQ : K.card ≤ Q) (hQ : 2 ≤ Q) (hd : Q ≤ d)
    (ht : scaleD d Q / Q ≤ 1/20) (hpos : 0 < tiltedHit v u d R) :
    scaleD d Q ≤ slope d Q K.card ∧
    slope d Q K.card ≤ scaleD d Q * (1+10*(scaleD d Q / Q)) ∧
    log (tiltedHit v u d R) ≤ log (p d Q) +
      ((Q:ℝ)-K.card) * stepCost d Q +
      slope d Q K.card * ((∑ i ∈ K, v i) - (K.card:ℝ)/Q) - charge v u d R := by
  let : Nonempty ↥K := hne.to_subtype
  let z := ∑ i ∈ K, v i
  let w := fun i : ↥K => v i.val
  let B := mixed z (List.replicate d w) univ
  have hw (i : ↥K) : 0 ≤ w i := (hu i.val).trans (hv i.val)
  have he : ∑ i, w i = z := sum_coe_sort K v
  have hz : z ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ K)
    (fun i _ _ => (hu i).trans (hv i))).trans_eq hs
  have hdrop : tiltedHit v u d R ≤ B * exp (-charge v u d R) := by
    unfold charge
    rw [← neg_mul]
    exact drop_after_penalty v u hu hv hs R K hK d
  have hb : 0 < B := pos_of_mul_pos_left (hpos.trans_le hdrop) (exp_pos _).le
  have hz0 : 0 < z := by
    have h := pos_total w hw d
    rw [he] at h
    exact h hb
  have h := finite_tangent w hw he hz0 hz (by simpa using hkQ : Fintype.card ↥K ≤ Q)
    hQ hd ht hb
  simp only [Fintype.card_coe] at h
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hq' : (0:ℝ) < Q := by linarith
  have hD : 0 ≤ scaleD d Q := mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg (sub_nonneg.mpr ((div_le_one hq').mpr (by linarith))) _)
  refine ⟨le_mul_of_one_le_right hD h.1, mul_le_mul_of_nonneg_left h.2.1 hD, ?_⟩
  have hlog := log_le_log hpos hdrop
  rw [log_mul hb.ne' (exp_pos _).ne', log_exp, ← sub_eq_add_neg] at hlog
  exact hlog.trans (sub_le_sub h.2.2 le_rfl)
end PaperB.Penalty87
#print axioms PaperB.Penalty87.raw_row_log
