module
public import SecantMix

@[expose] public section

/-! The combined implication from local second moments to pointwise mixing.
    The set Ω consists of the feasible configurations. For each site, the
    exterior is specified by a label, and the amplitude squared is its rate.
    The final transition matrix uses the ordinary rate-one redraws. -/

noncomputable section
open Real
open scoped Classical
namespace Flags.Secant

open Chain Walk

variable {Ω T V : Type*} [Fintype Ω] [Fintype V] [Nonempty V]

/-- Here J is the number of restriction stages. B bounds the negative log
    of every configuration mass, b bounds the cost per frozen site, c and h
    occur in the local second-moment assumption. The time is counted in
    individual random-site updates. -/
theorem sparse_mixing (p : Ω → ℝ) (X : V → Update Ω T) (N : V → Finset V)
    (e : Finset V → ℕ) (closed : Finset V → Prop)
    {J m : ℕ} {B b c h : ℝ}
    (hp : ∀ i, 0 < p i) (hsum : ∑ i, p i = 1)
    (ha : localComm p X N) (hr : ∀ x i, (X x).amp i ^ 2 ≤ 1)
    (hJ : 0 < J) (hB : 0 < B) (hb : 0 ≤ b) (hc : 0 < c) (hh : 0 ≤ h)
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
    {η : ℝ} (hη : 0 < η) {k t : ℕ}
    (htime : ((B/J+2)*(1+h*J)/c) * Fintype.card V * log (B / log (1+η)) ≤ (k:ℝ))
    (ht : k+k ≤ t) (x y : Ω) :
    |transition p X t x y / p y - 1| ≤ η := by
  have hl := sparse_entropy e closed hp ha hJ hB.le hb hc hh hatom hm hN he h0
    hs hg hscale hk hlocal hr
  exact pointwise hp hsum (by positivity) hl hB hatom hη htime ht x y

#print axioms sparse_mixing
end Flags.Secant
