module
public import Adaptive34

@[expose] public section

/-! The prescription and energy cutoffs can differ. The function e is an
edge count; h is the minimum number of incident edges for a closure step. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Flags.Secant.Adaptive

variable {Ω T V : Type*} [Fintype Ω] {p : Ω → ℝ} {X : V → Update Ω T}
  {N : V → Finset V} {D h m J : ℕ} {c δ b B : ℝ}

open Chain

lemma scaled_count (e : Finset V → ℕ) (closed : Finset V → Prop)
    (hh : 0 < h) (cap : ℕ) (he : Monotone e)
    (hs : ∀ W : Finset V, W.card ≤ cap → 2 * e W ≤ h * W.card)
    (hg : ∀ W : Finset V, ¬ closed W → W.card < cap →
      ∃ x ∉ W, e (insert x W) ≥ e W + h) :
    let u := fun W => 4 * e W / h
    Monotone u ∧ (∀ W : Finset V, W.card ≤ cap → u W ≤ 2 * W.card) ∧
    (∀ W : Finset V, ¬ closed W → W.card < cap →
      ∃ x ∉ W, u (insert x W) ≥ u W + 4) := by
  dsimp only
  refine ⟨fun _ _ hle => Nat.div_le_div_right (Nat.mul_le_mul_left 4 (he hle)),?_,?_⟩
  · intro W hw
    apply Nat.div_le_of_le_mul
    have hws := Nat.mul_le_mul_left 2 (hs W hw)
    nlinarith
  · intro W hn hw
    obtain ⟨x,hx,hg'⟩ := hg W hn hw
    refine ⟨x,hx,?_⟩
    apply (Nat.le_div_iff_mul_le hh).mpr
    have hf := Nat.div_mul_le_self (4*e W) h
    nlinarith

lemma site_l2 (hp : ∀ i, 0 < p i) (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1)
    (f : Ω → ℝ) (x : V) : mass p ((X x).site p f) ≤ mass p ((X x).Q p f) := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i).le
  change ((X x).site p f i)^2 ≤ ((X x).Q p f i)^2
  rw [(X x).site_apply p hp, Update.Q_apply, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg ((X x).amp i),hr x i]) (sq_nonneg _)

lemma twice_pair (hp : ∀ i, 0 < p i) (f g : Ω → ℝ) :
    -(mass p f + mass p g) ≤ 2 * pair p f g := by
  unfold mass tot pair
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  nlinarith only [mul_nonneg (hp i).le (sq_nonneg (f i + g i))]

lemma row_bound (U : Finset V) (hN : ∀ x, (N x).card ≤ D)
    (a : V → ℝ) (ha : ∀ x, 0 ≤ a x) :
    ∑ x ∈ U, ∑ y ∈ U, (if y ∈ N x then a x else 0) ≤ D * ∑ x ∈ U, a x := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (ha x)
  exact_mod_cast le_trans (card_le_card (show U.filter (fun y => y ∈ N x) ⊆ N x from
    fun _ hx => (mem_filter.mp hx).2)) (hN x)

lemma weighted_lower (U : Finset V) (f : Ω → ℝ)
    (hp : ∀ i, 0 < p i) (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1)
    (ha : localComm p X N) (hN : ∀ x, (N x).card ≤ D)
    (hs : ∀ x y, y ∈ N x ↔ x ∈ N y)
    {w : V → V → ℝ} (hw : feasible N U m w) :
    -(D * pair p f (gen p X U f)) ≤ weighted p X U w f := by
  let a := fun x => mass p ((X x).Q p f)
  let b := fun x y => if y ∈ N x then a x else 0
  have h₁ : ∑ x ∈ U, ∑ y ∈ U, b x y ≤ D * pair p f (gen p X U f) := by
    rw [← sum_mass]
    exact row_bound U hN a fun _ => mass_nn p hp _
  have h₂ : ∑ x ∈ U, ∑ y ∈ U, b y x ≤ D * pair p f (gen p X U f) := by
    rw [sum_comm]
    exact h₁
  have h₃ : -((∑ x ∈ U, ∑ y ∈ U, b x y) + ∑ x ∈ U, ∑ y ∈ U, b y x)
      ≤ 2 * weighted p X U w f := by
    unfold weighted
    rw [← sum_add_distrib, ← sum_neg_distrib, mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [← sum_add_distrib, ← sum_neg_distrib, mul_sum]
    refine sum_le_sum fun y hy => ?_
    by_cases h : y ∈ N x
    · simp only [b, ite_eq_left h, ite_eq_left ((hs x y).mp h), (hw x).2.1 y (mem_inter.mpr ⟨hy,h⟩),one_mul]
      refine le_trans ?_ (twice_pair hp _ _)
      exact neg_le_neg (add_le_add (site_l2 hp hr f x) (site_l2 hp hr f y))
    · have hn := mt (hs x y).mpr h
      simp only [b, ite_eq_right h, ite_eq_right hn, add_zero, neg_zero]
      refine mul_nonneg (by norm_num) (mul_nonneg ((hw x).1 y (mem_sdiff.mpr ⟨hy,h⟩)).1 ?_)
      rw [← far_pair p X N ha x y h f, ← Update.Q_mass]
      exact mass_nn p hp _
  linarith only [h₁,h₂,h₃]

open Walk
variable [Fintype V]

/-- The generator inequality is needed only below a Rayleigh quotient
    cutoff δ. The mandatory neighbourhoods are symmetric of size at most D.
    The number of prescriptions and this cutoff are independent inputs. -/
theorem thresholds [Nonempty V] (hsum : ∑ i, p i = 1) (e : Finset V → ℕ) (closed : Finset V → Prop)
    (hp : ∀ i, 0 < p i) (ha : localComm p X N)
    (hJ : 0 < J) (hB : 0 < B) (hb : 0 ≤ b) (hc : 0 < c) (hh : 0 < h) (hd : 0 < δ)
    (hN : ∀ x, (N x).card ≤ D) (hsym : ∀ x y, y ∈ N x ↔ x ∈ N y)
    (hatom : ∀ i, exp (-B) ≤ p i)
    (hm : 0 < m) (he : Monotone e) (h0 : closed ∅)
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → 2 * e W ≤ h * W.card)
    (hg : ∀ W : Finset V, ¬ closed W → W.card < 4*m*(J-1) →
      ∃ x ∉ W, e (insert x W) ≥ e W + h)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ B)
    (hk : ∀ U : Finset V, closed Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      connectedMass p X U (b*Uᶜ.card))
    (hlocal : ∀ U : Finset V, closed Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ f, ∃ w, feasible N U m w ∧
      (mass p (gen p X U f) ≤ δ * pair p f (gen p X U f) →
       c * pair p f (gen p X U f) ≤ weighted p X U w f))
    (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1)
    :
    let C := (B/J+2)*(1+((D+c)/δ)*J)/c
    (∀ f, entropy p f ≤ C * localVariance p X f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent p g ≤ C * ∑ x, tot p ((X x).conditionalEnt p g)) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent p ((Walk.step p X)^[t] g) ≤
       exp (-(t:ℝ)/(C*Fintype.card V)) * ent p g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, C*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y, |transition p X t x y / p y - 1| ≤ η) := by
  obtain ⟨he',hs',hg'⟩ := scaled_count e closed hh (4*m*(J-1)) he hs hg
  have hpos : 0 ≤ ((D : ℝ)+c)/δ := by positivity
  refine consequences hsum (fun W => 4 * e W / h) closed hp ha hJ hB hb hc hpos
    hatom hm he' h0 hs' hg' hscale hk ?_ hr
  intro U hcl hsize f
  obtain ⟨w,hw,hlow⟩ := hlocal U hcl hsize f
  refine ⟨w,hw,?_⟩
  by_cases hsml : mass p (gen p X U f) ≤ δ * pair p f (gen p X U f)
  · exact (hlow hsml).trans (le_add_of_nonneg_right (mul_nonneg hpos (mass_nn p hp _)))
  · have hlarge := mul_le_mul_of_nonneg_left (le_of_not_ge hsml) hpos
    have hid : ((D:ℝ)+c)/δ * (δ * pair p f (gen p X U f)) =
        ((D:ℝ)+c) * pair p f (gen p X U f) := by field_simp
    rw [hid] at hlarge
    linarith only [hlarge, weighted_lower U f hp hr ha hN hsym hw]

#print axioms scaled_count
#print axioms weighted_lower
#print axioms thresholds
end Flags.Secant.Adaptive
