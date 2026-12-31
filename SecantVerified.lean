module
public import SecantMain
public import SecantAT

@[expose] public section

/-! A single implication with the constants of Sections 1–3.
    The graph estimates required to instantiate it are separate hypotheses. -/

noncomputable section
open Real
open scoped Classical
namespace Flags.Secant
open Chain Walk

def coefficient (m : ℕ) (b γ c K : ℝ) :=
  (4*m*b/γ+b*K+2*(1+K))/c

private theorem choose_depth {n m : ℕ} {γ b K c : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hb : 0 < b) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ J : ℕ, 0 < J ∧ ((4*m*(J-1) : ℕ) : ℝ) ≤ γ*n ∧
      (J = 1 ∨ b*(2*m*J) ≤ b*n) ∧
      (b*n/J+2)*(1+K/n*J)/c ≤ coefficient m b γ c K := by
  let u := γ * n / (4*m)
  have hp : 0 < u := by unfold u; positivity
  let J := ⌈u⌉₊
  have hJ : 0 < J := Nat.ceil_pos.mpr hp
  have hJr : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hleft : γ * n ≤ J * (4 * (m:ℝ)) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil u)
  have hright : ((J:ℝ)-1)*(4*m) < γ*n := by
    apply (lt_div_iff₀ (by positivity)).mp
    exact sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hp.le)
  have hgn : γ*n ≤ (n:ℝ) := mul_le_of_le_one_left (by positivity) hγ'
  have hs : J = 1 ∨ 2 * (m:ℝ) * J ≤ n := by
    by_cases he : J = 1
    · exact Or.inl he
    right
    have ht : 2 ≤ (J:ℝ) := by exact_mod_cast (show 2 ≤ J by omega)
    linarith only [hright, hgn, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) m)]
  have hjn : (J:ℝ) ≤ (n:ℝ) := by
    rcases hs with hj | hs
    · exact_mod_cast (show J ≤ n by omega)
    have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    linarith only [hs,hJr,mul_le_mul_of_nonneg_right hm1 hJr.le]
  refine ⟨J,hJ,?_,hs.imp_right (fun hh => mul_le_mul_of_nonneg_left hh hb.le),?_⟩
  · push_cast [Nat.cast_sub hJ]
    linarith
  · unfold coefficient
    apply div_le_div_of_nonneg_right _ hc.le
    have h₁ : b*n/J ≤ 4*m*b/γ := by
      rw [div_le_div_iff₀ hJr hγ]
      linarith only [mul_le_mul_of_nonneg_left hleft hb.le]
    have h₂ : K/n*J ≤ K := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hjn hK
    have h₃ : b*n/J * (K/n*J) = b*K := by field_simp
    linarith only [h₁,h₂,h₃]

variable {Ω T V : Type*} [Fintype Ω] [Fintype V] [Nonempty V]

/-- The general local second moment theorem. Here n is the number of sites.
    The conclusions are the classical logarithmic Sobolev inequality, entropy
    tensorisation, exponential entropy contraction and uniform relative error
    from every deterministic start to every destination. -/
theorem local_second_moments (p : Ω → ℝ) (X : V → Update Ω T) (N : V → Finset V)
    (e : Finset V → ℕ) (closed : Finset V → Prop)
    {n m : ℕ} {b γ c K : ℝ} (hn : n = Fintype.card V)
    (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (ha : localComm p X N) (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hb : 0 < b) (hc : 0 < c) (hK : 0 ≤ K)
    (hatom : ∀ i, exp (-(b*n)) ≤ p i)
    (hm : 0 < m) (hN : ∀ x, (N x).card ≤ m) (he : Monotone e) (h0 : closed ∅)
    (hs : ∀ W : Finset V, (W.card:ℝ) ≤ γ*n → e W ≤ 2*W.card)
    (hg : ∀ W : Finset V, ¬ closed W → (W.card:ℝ) < γ*n →
      ∃ x ∉ W, e (insert x W) ≥ e W + 4)
    (hk : ∀ U : Finset V, closed Uᶜ → (Uᶜ.card:ℝ) ≤ γ*n →
      connectedMass p X U (b*Uᶜ.card))
    (hlocal : ∀ U : Finset V, closed Uᶜ → (Uᶜ.card:ℝ) ≤ γ*n →
      ∀ f, c * pair p f (gen p X U f) ≤ nearby p X U N f + K/n * mass p (gen p X U f)) :
    let C := coefficient m b γ c K
    (∀ f, entropy p f ≤ C * localVariance p X f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent p g ≤ C * ∑ x, tot p ((X x).conditionalEnt p g)) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent p ((step p X)^[t] g) ≤
      exp (-(t:ℝ)/(C*n)) * ent p g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, C*n*log (b*n / log (1+η)) ≤ (k:ℝ) →
      k+k ≤ t → ∀ x y, |transition p X t x y / p y - 1| ≤ η) := by
  subst n
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  have hn' : 0 < (Fintype.card V:ℝ) := n_pos V
  obtain ⟨J,hJ,hcap,hprice,hcoef⟩ := choose_depth hn hm hγ hγ' hb hK hc
  have small (s : ℕ) (ht : s ≤ 2*m*(J-1)) : (s:ℝ) ≤ γ*n := by
    have hh : 2*m*(J-1) ≤ 4*m*(J-1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    exact (Nat.cast_le.mpr (ht.trans hh)).trans hcap
  have hls (f : Ω → ℝ) : entropy p f ≤ coefficient m b γ c K * localVariance p X f := by
    have hstrong := sparse_entropy e closed hp ha hJ (b := b)
      (mul_nonneg hb.le hn'.le) hb.le hc (div_nonneg hK hn'.le) hatom hm hN he h0
      (fun W hw => hs W ((Nat.cast_le.mpr hw).trans hcap))
      (fun W h hw => hg W h ((Nat.cast_lt.mpr hw).trans_le hcap)) hprice
      (fun U h hu => hk U h (small _ hu)) (fun U h hu => hlocal U h (small _ hu)) hr f
    exact hstrong.trans (mul_le_mul_of_nonneg_right hcoef
      ((gen_nn p X Finset.univ hp f).trans (drop_rates hp hr f)))
  have hC : 0 < coefficient m b γ c K := by unfold coefficient; positivity
  exact ⟨hls,fun _ h => tensorisation_conditional hp hC.le hls h,
    fun _ h => entropy_decay hp hsum hC hls h,
    fun _ hη _ _ ht hstep => pointwise hp hsum hC hls (mul_pos hb hn') hatom hη ht hstep⟩

#print axioms local_second_moments
end Flags.Secant
