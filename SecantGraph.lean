module
public import SecantSchedule
public import SecantClosure

@[expose] public section

/-! Consequences for sparse restrictions. Here the set W of sites excluded
    from the generator can grow by a neighbourhood and additional closure.
    A lower bound on the mass of each reachable fibre suffices. -/

noncomputable section
open Real
open scoped Classical
namespace Flags.Secant.Chain

variable {Ω T V : Type*} [Fintype Ω] [Fintype V]
variable {p : Ω → ℝ} {X : V → Update Ω T} {N : V → Finset V}
variable {J m : ℕ} {b B c h : ℝ}

omit [Fintype V] in
lemma component_of_fibres {U : Finset V} {L : ℝ} {α : Type*} [DecidableEq α]
    (hp : ∀ i, 0 < p i) (l : Ω → α)
    (hm : ∀ i, exp (-L) ≤ ∑ j, if l i = l j then p j else 0)
    (hc : ∀ i j, l i = l j → Relation.ReflTransGen (edge X U) i j) :
    connectedMass p X U L := by
  intro i
  apply (hm i).trans
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · rename_i hij
    rw [ite_eq_left (hc i j hij)]
  · split
    · exact (hp j).le
    · exact le_refl _

/-- Sum of expected conditional variances, without the update rates. -/
def localVariance (p : Ω → ℝ) (X : V → Update Ω T) (f : Ω → ℝ) :=
  ∑ x, ∑ i, p i * (f i - (X x).avg p f i)^2

lemma drop_rates (hp : ∀ i, 0 < p i) (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1) (f : Ω → ℝ) :
    pair p f (gen p X Finset.univ f) ≤ localVariance p X f := by
  rw [← sum_mass]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
  change p i * ((X x).Q p f i)^2 ≤ _
  rw [Update.Q_apply, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (hr x i) |> fun h => mul_le_mul_of_nonneg_left h (hp i).le

omit [Fintype V] in
lemma price {j : ℕ} {W : Finset V} (hb : 0 ≤ b) (hJ : 0 < J)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ B) (hj : j < J) (hw : W.card ≤ 2*m*j) :
    b * W.card ≤ B * j / J := by
  rcases hscale with he | hs
  · have hz : j = 0 := by omega
    rw [hz, mul_zero] at hw
    simp [Nat.eq_zero_of_le_zero hw, hz]
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hJ : 0 < (J : ℝ))]
    have hc : (W.card : ℝ) ≤ 2*m*j := by exact_mod_cast hw
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb)
      (Nat.cast_nonneg (α := ℝ) J)
    linarith only [h₁, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) j)]

/-- The sparse-closure version of the local second moment theorem.
    B bounds the logarithm of inverse atom mass. The log inverse component
    mass of the free-site chain is at most b times the removed count.
    The role of e is played by the number of internal edges. -/
theorem sparse_entropy (e : Finset V → ℕ) (closed : Finset V → Prop)
    (hp : ∀ i, 0 < p i) (ha : localComm p X N)
    (hJ : 0 < J) (hB : 0 ≤ B) (hb : 0 ≤ b) (hc : 0 < c) (hh : 0 ≤ h)
    (hatom : ∀ i, exp (-B) ≤ p i)
    (hm : 0 < m) (hN : ∀ x, (N x).card ≤ m) (he : Monotone e) (h0 : closed ∅)
    (hs : ∀ W : Finset V, W.card ≤ 4*m*(J-1) → e W ≤ 2*W.card)
    (hg : ∀ W : Finset V, ¬ closed W → W.card < 4*m*(J-1) →
      ∃ x ∉ W, e (insert x W) ≥ e W + 4)
    (hscale : J = 1 ∨ b * (2*m*J) ≤ B)
    (hk : ∀ U : Finset V, closed Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      connectedMass p X U (b*Uᶜ.card))
    (hlocal : ∀ U : Finset V, closed Uᶜ → Uᶜ.card ≤ 2*m*(J-1) →
      ∀ f, c * pair p f (gen p X U f) ≤ nearby p X U N f + h * mass p (gen p X U f))
    (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1)
    (f : Ω → ℝ) :
    entropy p f ≤ ((B/J+2)*(1+h*J)/c) * localVariance p X f := by
  obtain ⟨stage,hstart,hsmall,hnext⟩ := Closure.stages hJ hm hN he h0 hs hg
  have small (j) (hj : j < J) (U) (hu : stage j U) :
      closed Uᶜ ∧ Uᶜ.card ≤ 2*m*(J-1) := by
    obtain ⟨hclosed,hw⟩ := hsmall j hj U hu
    exact ⟨hclosed,hw.trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt hj))⟩
  have floors (j) (hj : j < J) (U) (hu : stage j U) : connectedMass p X U (B*j/J) := by
    obtain ⟨hclosed,hw⟩ := small j hj U hu
    exact connectedMass_mono (hk U hclosed hw) (price hb hJ hscale hj (hsmall j hj U hu).2)
  have cost := schedule_entropy stage hp ha hJ hB hc hh hatom hnext floors
    (fun j hj U hu => hlocal U (small j hj U hu).1 (small j hj U hu).2) hstart f
  exact cost.trans (mul_le_mul (Budget.C_upper hJ hB hc hh) (drop_rates hp hr f)
    (gen_nn p X Finset.univ hp f) (by positivity))

#print axioms sparse_entropy
end Flags.Secant.Chain
