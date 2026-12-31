module
public import Vector38
public import Block39

@[expose] public section

/-! Derive the relative empirical inequality from actual conditional
expectations. No identities for a free-standing residual are assumed. -/
noncomputable section
open scoped Classical
open Finset Flags Flags.Secant
namespace PaperB.Relative

variable {Ω T I : Type*} [Fintype Ω] [Fintype I] {p : Ω → ℝ}

def within (P : Update Ω T) (s i : Ω) :=
  if P.label s = P.label i then i else s

omit [Fintype Ω] in
lemma within_label (P : Update Ω T) (s i : Ω) :
    P.label s = P.label (within P s i) := by
  unfold within
  split <;> simp_all

lemma within_avg (P : Update Ω T) (p f : Ω → ℝ) (s : Ω) :
    avg (P.w p s) (fun i => f (within P s i)) = P.avg p f s := by
  refine sum_congr rfl fun i _ => ?_
  by_cases he : P.label s = P.label i
  · simp [within,he]
  · simp [Update.w,he]

lemma within_const (P : Update Ω T) (p f : Ω → ℝ) (s i : Ω) :
    P.avg p f s = P.avg p f (within P s i) := P.same p (within_label _ _ _) _

lemma stationary (P : Update Ω T) (hp : ∀ i, 0 < p i) (f : Ω → ℝ) :
    (∑ s, p s * P.avg p f s) = ∑ s, p s * f s := by
  have h := P.avg_symm p (fun _ => 1) f
  have hfix : P.avg p (fun _ => 1) = (fun _ => 1) :=
    funext (P.fixed p hp _ (fun _ _ _ => rfl))
  rw [hfix] at h
  simpa [pair] using h.symm

def sample (P : I → Update Ω T) (k : I × Ω) (i : Ω) := within (P k.1) k.2 i
def prob (P : I → Update Ω T) (p : Ω → ℝ) (k : I × Ω) := (P k.1).w p k.2
def weight (w : I → ℝ) (p : Ω → ℝ) (k : I × Ω) := w k.1 * p k.2

lemma integrate (P : I → Update Ω T) (hp : ∀ s, 0 < p s) (w : I → ℝ)
    (f : I → Ω → ℝ) :
    (∑ k, weight w p k * avg (prob P p k) (fun i => f k.1 (sample P k i))) =
      ∑ j, w j * ∑ s, p s * f j s := by
  rw [Fintype.sum_prod_type]
  simp only [weight, sample, prob, within_avg, mul_assoc, ← Finset.mul_sum,
    stationary _ hp]

def observed (w : I → ℝ) (Y : I → Ω → ℝ) (s : Ω) : ℝ := ∑ j, w j * Y j s
def predict (P : I → Update Ω T) (p : Ω → ℝ) (w : I → ℝ) (Y : I → Ω → ℝ) :=
  observed w (fun j => (P j).avg p (Y j))

lemma aggregate (P : I → Update Ω T) (hp : ∀ s, 0 < p s) (w : I → ℝ)
    (Y : I → Ω → ℝ) (F : Ω → ℝ) (r : ℝ) :
    (∑ k, weight w p k * avg (prob P p k) (fun i =>
      (Y k.1 (sample P k i) + r * avg (prob P p k) (fun l => Y k.1 (sample P k l))) *
        F (sample P k i))) =
    ∑ s, p s * ((observed w Y s + r * predict P p w Y s) * F s) := by
  let f := fun j s => (Y j s + r * (P j).avg p (Y j) s) * F s
  trans ∑ j, w j * ∑ s, p s * f j s
  · rw [← integrate P hp w f]
    apply sum_congr rfl
    intro k _
    congr 1
    unfold avg
    refine sum_congr rfl fun i _ => ?_
    change _ * ((_ + r * avg ((P k.1).w p k.2)
      (fun l => Y k.1 (within (P k.1) k.2 l))) * _) = _
    rw [within_avg, within_const _ _ _ _ i]
    rfl
  · simp only [f, observed, predict, Finset.mul_sum, Finset.sum_mul, ← sum_add_distrib]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma variances (P : I → Update Ω T) (hp : ∀ s, 0 < p s) (w : I → ℝ) (G : Ω → ℝ) :
    (∑ k, weight w p k * avg (prob P p k) (fun i =>
      (G (sample P k i) - avg (prob P p k) (fun l => G (sample P k l)))^2)) =
      ∑ j, w j * mass p (G - (P j).avg p G) := by
  let f := fun j s => (G s - (P j).avg p G s)^2
  change _ = ∑ j, w j * ∑ s, p s * f j s
  rw [← integrate P hp w f]
  apply sum_congr rfl
  intro k _
  congr 1
  unfold avg
  refine sum_congr rfl fun i _ => ?_
  change _ * ((_ - avg ((P k.1).w p k.2)
    (fun l => G (within (P k.1) k.2 l)))^2) = _
  rw [within_avg, within_const _ _ _ _ i]
  rfl

def oscillates (P : I → Update Ω T) (p : Ω → ℝ) (w : I → ℝ)
    (Y : I → Ω → ℝ) (e : ℝ) :=
  let a := observed w Y
  let b := predict P p w Y
  ∀ j s t, (P j).label s = (P j).label t →
    |(a s - b s) - (a t - b t)| + |(a s + b s) - (a t + b t)| ≤ e

/-- The two averages in the relative inequality are the observed
tests and the conditional predictions for the very same experiments. -/
theorem empirical (P : I → Update Ω T) (hp : ∀ s, 0 < p s)
    (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) (Y : I → Ω → ℝ)
    (h0 : ∀ j s, 0 ≤ Y j s) (h1 : ∀ j s, Y j s ≤ 1)
    {e : ℝ} (he : 0 ≤ e) (ho : oscillates P p w Y e) (G : Ω → ℝ) :
    let a := observed w Y
    let b := predict P p w Y
    (∑ s, p s * (G s^2 * (a s - b s)^2 / (a s + b s))) ≤
      3 * (8 * ∑ j, w j * mass p (G - (P j).avg p G) + e * mass p G) := by
  dsimp only
  rw [← variances P hp w G]
  apply nonnegative p _ _ G (weight w p) (prob P p)
    (fun k i => Y k.1 (sample P k i)) (sample P) hp
  · exact fun k => mul_nonneg (hw _) (hp _).le
  · intro k i
    unfold prob Update.w
    apply div_nonneg _ ((P k.1).denom_pos p hp k.2).le
    split
    · exact (hp _).le
    · exact le_rfl
  · exact fun k => (P k.1).row_sum p hp k.2
  · exact he
  · exact fun k i => h0 _ _
  · exact fun k i => h1 _ _
  · intro k i l
    exact ho k.1 _ _ ((within_label _ k.2 i).symm.trans (within_label _ k.2 l))
  · intro F
    simpa only [residual, neg_one_mul, sub_eq_add_neg] using aggregate P hp w Y F (-1)
  · intro F
    simpa only [height, one_mul] using aggregate P hp w Y F 1

#print axioms empirical
end PaperB.Relative

namespace PaperB.Network
open Relative
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I] (G : Network V)

/-- Relative error in a family of redraws on independent sets, allowing
skips decided by the exterior. This includes selectors and independent
masks. The oscillation and incidence estimates must be given by the user
of the lemma. -/
theorem local_test (u : ℝ) (hu : 1 ≤ u) (U : I → Finset V)
    (hi : ∀ j, G.independent (U j)) (m : ∀ j, G.Plan C (U j))
    (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) {b : ℝ}
    (hb : ∀ x, (∑ j, if x ∈ U j then w j else 0) ≤ b)
    (Y : I → G.State C → ℝ) (h0 : ∀ j s, 0 ≤ Y j s) (h1 : ∀ j s, Y j s ≤ 1)
    {e : ℝ} (he : 0 ≤ e)
    (ho : oscillates (fun j => G.selected (m j)) G.uniform w Y e) (F : G.State C → ℝ) :
    let a := observed w Y
    let z := predict (fun j => G.selected (m j)) G.uniform w Y
    (∑ s, G.uniform s * (F s^2 * (a s - z s)^2 / (a s + z s))) ≤
      3 * (8 * (b * ((u+1) * pair G.uniform F
        (Chain.gen G.uniform (G.siteLaw C u) univ F))) + e * mass G.uniform F) := by
  refine (empirical _ G.uniform_pos w hw Y h0 h1 he ho F).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (G.selected_cost u hu U hi m w hw hb F)
      (by norm_num : (0:ℝ) ≤ 8)) le_rfl) (by norm_num)

#print axioms local_test
end PaperB.Network
