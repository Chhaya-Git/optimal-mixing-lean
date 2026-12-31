module
public import SecantCommon
public import SecantScalar

@[expose] public section

/-! An update resamples the state from a conditional law given an exterior label.
    Its rate is the square of a real amplitude constant on each such fibre. -/

noncomputable section
open scoped Classical
namespace Flags.Secant

structure Update (Ω T : Type*) where
  label : Ω → T
  amp : Ω → ℝ
  outside : ∀ i j, label i = label j → amp i = amp j

namespace Update
variable {Ω T : Type*} [Fintype Ω] (X : Update Ω T) (p : Ω → ℝ)

def denom (i : Ω) : ℝ := ∑ j, if X.label i = X.label j then p j else 0
def w (i j : Ω) : ℝ := (if X.label i = X.label j then p j else 0) / X.denom p i
def avg (f : Ω → ℝ) (i : Ω) := ∑ j, X.w p i j * f j

lemma same {i j : Ω} (h : X.label i = X.label j) (f : Ω → ℝ) :
    X.avg p f i = X.avg p f j := by
  simp only [avg, w, denom, h]

lemma denom_pos (hp : ∀ i, 0 < p i) (i : Ω) : 0 < X.denom p i := by
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · split
    · apply le_of_lt (hp j)
    · exact le_rfl
  · simpa using hp i

lemma row_sum (hp : ∀ i, 0 < p i) (i : Ω) : (∑ j, X.w p i j) = 1 := by
  unfold w
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self (X.denom_pos p hp i).ne'

lemma reversible (i j : Ω) : p i * X.w p i j = p j * X.w p j i := by
  by_cases h : X.label i = X.label j
  · simp only [w, denom, h, ↓reduceIte]
    ring
  · simp [w, h, Ne.symm h]

lemma fixed (hp : ∀ i, 0 < p i) (k : Ω → ℝ)
    (hk : ∀ i j, X.label i = X.label j → k i = k j) (i : Ω) :
    X.avg p k i = k i := by
  calc
    _ = ∑ j, X.w p i j * k i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : X.label i = X.label j
      · rw [hk i j h]
      · simp [w, h]
    _ = _ := by rw [← Finset.sum_mul, X.row_sum p hp, one_mul]

lemma avg_symm (f g : Ω → ℝ) :
    pair p (X.avg p f) g = pair p f (X.avg p g) := by
  simp only [pair, avg, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linarith only [congrArg (· * (f i * g j)) (X.reversible p j i)]

lemma centre (hp : ∀ i, 0 < p i) (f k : Ω → ℝ)
    (hk : ∀ i j, X.label i = X.label j → k i = k j) :
    (∑ i, p i * (k i * (f i - X.avg p f i))) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  change pair p k f - pair p k (X.avg p f) = 0
  rw [← X.avg_symm, show X.avg p k = k from funext (X.fixed p hp k hk), sub_self]

def Q : Op Ω where
  toFun f i := X.amp i * (f i - X.avg p f i)
  map_add' f g := by
    ext i
    simp only [avg, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a f := by
    ext i
    simp only [avg, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm _ a,
      ← Finset.mul_sum]
    ring

def site := (X.Q p).comp (X.Q p)

lemma Q_apply (f : Ω → ℝ) (i : Ω) :
    X.Q p f i = X.amp i * (f i - X.avg p f i) := rfl

lemma avg_amp (g : Ω → ℝ) (i : Ω) :
    X.avg p (fun j => X.amp j * g j) i = X.amp i * X.avg p g i := by
  simp only [avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : X.label i = X.label j
  · rw [X.outside i j h]
    ring
  · simp [w, h]

lemma Q_symm (f g : Ω → ℝ) : pair p (X.Q p f) g = pair p f (X.Q p g) := by
  have h := X.avg_symm p f (fun i => X.amp i * g i)
  simp only [pair, X.avg_amp] at h
  simp only [pair, X.Q_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [show (∑ i, p i * (X.amp i * X.avg p f i * g i)) =
           ∑ i, p i * (X.avg p f i * (X.amp i * g i)) from
    Finset.sum_congr rfl fun i _ => by ring, h]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma site_apply (hp : ∀ i, 0 < p i) (f : Ω → ℝ) (i : Ω) :
    X.site p f i = X.amp i ^ 2 * (f i - X.avg p f i) := by
  have h : X.avg p (X.Q p f) i = 0 := by
    change X.avg p (fun j => X.amp j * (f j - X.avg p f j)) i = _
    rw [X.avg_amp]
    have hz : X.avg p (fun j => f j - X.avg p f j) i =
        X.avg p f i - X.avg p (X.avg p f) i := by
      simp only [avg, mul_sub, Finset.sum_sub_distrib]
    rw [hz, X.fixed p hp (X.avg p f) (fun _ _ he => X.same p he f), sub_self, mul_zero]
  change X.Q p (X.Q p f) i = _
  rw [X.Q_apply, h, X.Q_apply]
  ring

lemma Q_mass (f : Ω → ℝ) : mass p (X.Q p f) = pair p f (X.site p f) :=
  (pair_self p (X.Q p f)).symm.trans (X.Q_symm p f (X.Q p f))

lemma site_flow (hp : ∀ i, 0 < p i) (f : Ω → ℝ) (hf : mass p f = 1) :
    flow p f (X.site p f) ≤ entropy p (X.Q p f) + 2 * mass p (X.Q p f) := by
  simp only [flow, X.site_apply p hp, entropy, mass, X.Q_apply, mul_pow]
  apply secant_bound (u := X.avg p f) (r := fun i => X.amp i ^ 2) hp
    (fun _ => sq_nonneg _) hf
  intro k
  apply X.centre p hp f (fun i => k (X.avg p f i) (X.amp i ^ 2))
  intro i j hij
  rw [X.same p hij f, X.outside i j hij]

#print axioms site_flow
end Update
end Flags.Secant
