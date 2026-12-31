module
public import Colours38

@[expose] public section
/-! Variance cost of fixed finite redraws in §11. The inequality
uses only orthogonality at the first update and contraction on the
remaining difference. No independence of the sites is needed for this
cost bound. Interpreting a product as a single conditional expectation
is a separate matter. -/

noncomputable section
open scoped Classical
open Finset
namespace Flags.Secant.Redraw
variable {Ω T V I : Type*} [Fintype Ω] {p : Ω → ℝ}

lemma one (hp : ∀ i, 0 < p i) (P : Update Ω T) (f g : Ω → ℝ) :
    mass p (f - P.avg p g) ≤ mass p (f - P.avg p f) + mass p (f - g) := by
  have h := P.centre p hp f (P.avg p (f-g)) (fun _ _ e => P.same p e _)
  have hg (i) : P.avg p (f-g) i = P.avg p f i - P.avg p g i := by
    simp [Update.avg, mul_sub, sum_sub_distrib]
  have hn := Walk.projection hp P (f-g)
  have he : mass p (P.avg p (f-g)) ≤ mass p (f-g) :=
    le_trans (le_add_of_nonneg_right (sum_nonneg (fun i _ =>
      mul_nonneg (hp i).le (sq_nonneg _)))) hn.le
  refine le_trans (le_of_eq ?_) (add_le_add (le_refl _) he)
  rw [← add_zero (mass p (f-P.avg p f) + _), ← (show
    2 * (∑ i, p i * (P.avg p (f-g) i * (f i - P.avg p f i))) = 0 by rw [h,mul_zero])]
  unfold mass tot
  rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply, hg]; ring

def scan (p : Ω → ℝ) (X : V → Update Ω T) (f : Ω → ℝ) : List V → Ω → ℝ
  | [] => f
  | x :: xs => (X x).avg p (scan p X f xs)

theorem cost (hp : ∀ i, 0 < p i) (X : V → Update Ω T) (f : Ω → ℝ)
    (l : List V) (h : l.Nodup) :
    mass p (f - scan p X f l) ≤ ∑ x ∈ l.toFinset, mass p (f - (X x).avg p f) := by
  induction l with
  | nil => simp [scan,mass,tot]
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp h
    rw [scan, List.toFinset_cons, sum_insert (by simpa)]
    exact (one hp _ _ _).trans (add_le_add (le_refl _) (ih hd))

lemma cost_site (hp : ∀ i, 0 < p i) (P : Update Ω T) (f : Ω → ℝ)
    {a : ℝ} (ha : ∀ i, 1 ≤ a * P.amp i ^ 2) :
    mass p (f - P.avg p f) ≤ a * mass p (P.Q p f) := by
  unfold mass tot
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  simp only [Update.Q_apply, Pi.sub_apply, mul_pow]
  calc
    _ ≤ (a * P.amp i ^ 2) * (p i * (f i - P.avg p f i) ^ 2) :=
      le_mul_of_one_le_left (mul_nonneg (hp i).le (sq_nonneg _)) (ha i)
    _ = _ := by ring

/-- Fractional incidence bound. An experiment index may contain a random
mask. Only the total weight of the indices using each site is charged. -/
theorem incidence [Fintype V] [Fintype I] (hp : ∀ i, 0 < p i)
    (X : V → Update Ω T) (f : Ω → ℝ) (l : I → List V) (w : I → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hr : ∀ x i, 1 ≤ a * (X x).amp i ^ 2)
    (hw : ∀ j, 0 ≤ w j) (hd : ∀ j, (l j).Nodup)
    (hb : ∀ x, (∑ j, if x ∈ l j then w j else 0) ≤ b) :
    (∑ j, w j * mass p (f - scan p X f (l j))) ≤
      b * (a * pair p f (Chain.gen p X univ f)) := by
  let E := fun x => a * mass p ((X x).Q p f)
  have hcost (j) : w j * mass p (f - scan p X f (l j)) ≤
      ∑ x, (if x ∈ l j then w j else 0) * E x := by
    have h : mass p (f - scan p X f (l j)) ≤ ∑ x ∈ (l j).toFinset, E x :=
      (cost hp X f _ (hd j)).trans (sum_le_sum fun x _ => cost_site hp _ _ (hr x))
    refine (mul_le_mul_of_nonneg_left h (hw j)).trans_eq ?_
    rw [Finset.mul_sum]
    simp only [ite_mul, zero_mul, ← sum_filter]
    rw [show (univ.filter fun x => x ∈ l j) = (l j).toFinset by ext; simp]
  apply le_trans (sum_le_sum fun j _ => hcost j)
  rw [sum_comm, ← Chain.sum_mass, Finset.mul_sum, Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (mul_nonneg ha (Chain.mass_nn p hp _))

/-- In a marked environment the list may lose one additional colour.
With u = κ log d ≥ 1 the per-site rate is at least 1/(u+1). -/
lemma one_ban {u p a : ℝ} (hu : 1 ≤ u) (hp : 1 ≤ p) (ha : a ≤ p+1) :
    1 ≤ (u+1) * (p / max u a) := by
  rw [← mul_div_assoc, le_div_iff₀ (lt_of_lt_of_le (by linarith : 0 < u) (le_max_left u a)),
    one_mul, max_le_iff]
  have ht := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ u)
  constructor <;> nlinarith

#print axioms cost
#print axioms incidence
#print axioms one_ban
end Flags.Secant.Redraw
