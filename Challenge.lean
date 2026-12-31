module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Colourings of a uniform simple regular graph

When can a sequence of single-vertex updates connect every pair of proper
colourings? The isolation and rapid-mixing tests below leave at most one
palette undecided. Outside a sparse set of degrees they give consecutive
endpoints. The last five statements specify the graph, probability, time
and error quantifiers explicitly. The statement module imports only Mathlib.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Real Finset Filter
namespace Flags
variable {I : Type*} [Fintype I]
/-- The function x log x, with value zero at zero. -/
def plog (a : ℝ) := a * log a
/-- The mean of X under weights p. -/
def tot (p X : I → ℝ) := ∑ i, p i * X i
/-- Entropy of X with respect to the weights p. -/
def ent (p X : I → ℝ) := (∑ i, p i * plog (X i)) - plog (tot p X)
end Flags

/- Lean caches the auxiliary proofs for real numerals within one module.
Give the repeated witnesses stable names on both sides of the comparison. -/
namespace PaperB.ComparedNumerals
scoped instance (priority := high) two : Nat.AtLeastTwo 2 := ⟨by decide⟩
scoped instance (priority := high) four : Nat.AtLeastTwo 4 := ⟨by decide⟩
scoped instance (priority := high) ten : Nat.AtLeastTwo 10 := ⟨by decide⟩
end PaperB.ComparedNumerals

namespace PaperB
/-- A simple undirected graph with finite neighbourhoods, no loops and symmetric adjacency. -/
structure Network (V : Type*) where
  nb : V → Finset V
  loopless : ∀ x, x ∉ nb x
  sym : ∀ x y, y ∈ nb x ↔ x ∈ nb y
namespace Network
variable {V C : Type*} (G : Network V)
/-- Adjacent vertices have distinct colours. -/
def proper (s : V → C) : Prop := ∀ x, ∀ y ∈ G.nb x, s x ≠ s y
/-- A proper colouring of G with colours in C. -/
abbrev State (C : Type*) := {s : V → C // G.proper s}
variable [Fintype C]
/-- The colours absent from the neighbours of x, including the current colour. -/
def legal (x : V) (s : G.State C) : Finset C :=
  univ.filter fun a => ∀ y ∈ G.nb x, a ≠ s.val y
lemma allowed (x : V) (s : G.State C) (a : C) :
    a ∈ G.legal x s ↔ ∀ y ∈ G.nb x, a ≠ s.val y := by simp [legal]
lemma proper_update {x : V} {s : G.State C} {a : C} (ha : a ∈ G.legal x s) :
    G.proper (Function.update s.val x a) := by
  intro y z hyz
  have hne : y ≠ z := by rintro rfl; exact G.loopless _ hyz
  by_cases hy : y = x
  · subst y
    simpa [Function.update_of_ne hne.symm] using (G.allowed _ _ _).mp ha z hyz
  by_cases hz : z = x
  · subst z
    simpa [Function.update_of_ne hy] using ((G.allowed _ _ _).mp ha y ((G.sym _ _).mp hyz)).symm
  simpa [Function.update_of_ne hy, Function.update_of_ne hz] using s.property y z hyz
/-- Change x to a legal proposed colour. Ignore an illegal proposal. -/
def paint (x : V) (s : G.State C) (a : C) : G.State C :=
  if h : a ∈ G.legal x s then ⟨Function.update s.val x a, G.proper_update h⟩ else s
variable [Fintype V]
/-- The mass of each proper colouring under the uniform law. -/
def uniform (_s : G.State C) : ℝ := (Fintype.card (G.State C) : ℝ)⁻¹
/-- Expected value after a uniform legal update at x. -/
def draw (x : V) (f : G.State C → ℝ) (s : G.State C) : ℝ :=
  (∑ a ∈ G.legal x s, f (G.paint x s a)) / (G.legal x s).card
/-- The heat-bath operator chooses a uniform site and then a uniform legal colour. -/
def heat (f : G.State C → ℝ) (s : G.State C) : ℝ :=
  (∑ x, G.draw x f s) / Fintype.card V
/-- A single legal update inside U. Allowing self-loops has no effect on connectivity. -/
def move (U : Finset V) (s t : G.State C) : Prop :=
  ∃ x ∈ U, ∃ a ∈ G.legal x s, G.paint x s a = t
end Network

open scoped PaperB.ComparedNumerals
namespace Draw84
/-- Probability of seeing all m specified symbols in d independent draws with mass x per symbol. -/
def cover (x : ℝ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | _+1, 0 => 1
  | d+1, m+1 => (1 - ((m:ℝ)+1)*x)*cover x d (m+1) +
                        ((m:ℝ)+1)*x*cover x d m
/-- Probability that a uniform word of length d on k letters contains every letter. -/
def p (d k : ℕ) := cover (1 / (k:ℝ)) d k
/-- The exponential rate for the isolated-colouring count. -/
def rate (d q : ℕ) := log (q:ℝ) + (d:ℝ)/2 * log (1-1/(q:ℝ)) + log (p d (q-1))
/-- The one possible undecided palette has a rate strictly between the two tests. -/
def BetweenTests (d q : ℕ) : Prop :=
  0 < d ∧ 2 ≤ q ∧ 100 ≤ log (d:ℝ) ∧
  |(d:ℝ) / q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10 ∧
  -(1/(q:ℝ)) < rate d q ∧ rate d q < exp (-(log (d:ℝ))^2/10)
end Draw84

namespace Results110
open Flags
variable {V : Type*} [Fintype V]
/-- Rapid-side test, using the occupancy recurrence. -/
def Q (d q : ℕ) : Prop :=
  let ℓ := log (d:ℝ)
  let L := ℓ - 2*log ℓ + log 2
  let r := (d:ℝ)/q
  2 ≤ q ∧ q ≤ 2*d ∧ (r ≤ L-1/10 ∨ (|r-L| ≤ 1/10 ∧ Draw84.rate d q ≤ -1/(q:ℝ)))
/-- The common constant for the two functional inequalities. -/
def coefficient (d : ℕ) : ℝ :=
  (10 : ℝ) ^ (12 : ℕ) * (d : ℝ) ^ (3 : ℕ) * (Real.log (d : ℝ)) ^ (11 : ℕ)
/-- Log-Sobolev inequality when each vertex has update rate one. -/
def LS (G : Network V) (d q : ℕ) : Prop :=
  ∀ f : G.State (Fin q) → ℝ, ent G.uniform (fun i => f i ^ 2) ≤
    coefficient d * ∑ x, ∑ i, G.uniform i * (f i - G.draw x f i)^2
/-- Tensorisation of entropy into the sum of single-site conditional entropies. -/
def ET (G : Network V) (d q : ℕ) : Prop :=
  ∀ g : G.State (Fin q) → ℝ, (∀ i, 0 ≤ g i) → ent G.uniform g ≤
    coefficient d * ∑ x, ∑ i, G.uniform i *
      (G.draw x (fun j => plog (g j)) i - plog (G.draw x g i))
/-- Maximum relative error over all starting and ending states. -/
def accuracy (G : Network V) (q : ℕ) (η : ℝ) (t : ℕ) :=
  ∀ x y : G.State (Fin q),
    |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x /
      G.uniform y - 1| ≤ η
/-- Sufficient number of single-site updates at prescribed relative error. -/
def time (d n : ℕ) (η : ℝ) : ℝ :=
  (10 : ℝ) ^ (14 : ℕ) * (n : ℝ) *
    ((d : ℝ) ^ (3 : ℕ) * (Real.log (d : ℝ)) ^ (11 : ℕ) * Real.log (n : ℝ) + Real.log (1 / η))
/-- The degree dependence in the coarser time bound. -/
def timeCoefficient (d : ℕ) : ℝ :=
  (10 : ℝ) ^ (14 : ℕ) * (d : ℝ) ^ (3 : ℕ) * (Real.log (d : ℝ)) ^ (11 : ℕ)
/-- The fraction of functions from d positions to q−1 colours that are surjective. -/
def coverFraction (d q : ℕ) : ℝ :=
  (Fintype.card {f : Fin d → Fin (q-1) // Function.Surjective f} : ℝ) /
    Fintype.card (Fin d → Fin (q-1))
end Results110

namespace Overlap107
open Results110
variable {V C : Type} {n : ℕ}
/-- At least one proper colouring exists. -/
def feasible140 (G : Network V) (q : ℕ) : Prop := Nonempty (G.State (Fin q))
/-- Finite paths of single-vertex updates join every pair of proper colourings. -/
def linked140 [Fintype V] (G : Network V) (q : ℕ) : Prop :=
  ∀ s t : G.State (Fin q), Relation.ReflTransGen (G.move univ) s t
/-- There are q! representatives from distinct connected components. -/
def components140 [Fintype V] (G : Network V) (q : ℕ) : Prop :=
  ∃ S : Finset (G.State (Fin q)), S.card = q.factorial ∧
    ∀ s ∈ S, ∀ t ∈ S, Relation.ReflTransGen (G.move univ) s t → t = s
/-- Each vertex sees every colour except its own in its neighbourhood. -/
def frozen115 {q : ℕ} (G : Network V) (c : V → Fin q) :=
  ∀ v, (∀ w ∈ G.nb v, c w ≠ c v) ∧ ∀ a ≠ c v, ∃ w ∈ G.nb v, c w = a
variable [Fintype V] [Fintype C] {G : Network V}
/-- Number of isolated proper q-colourings. -/
def Y115 (q : ℕ) (G : Network V) : ℝ :=
  (univ.filter fun c : V → Fin q => frozen115 G c).card
/-- Indicator of an event in the colouring space. -/
def flag139 (A : Finset (G.State C)) (t : G.State C) : ℝ := if t ∈ A then 1 else 0
/-- Indicator of a singleton colouring. -/
def atom139 (s t : G.State C) := @ite ℝ (s = t) (Classical.propDecidable _) 1 0
/-- Half the sum of absolute differences from the uniform mass after k updates. -/
def half153 {q : ℕ} (x : G.State (Fin q)) (k : ℕ) : ℝ :=
  (∑ y, |G.heat^[k] (atom139 y) x - G.uniform y|)/2
/-- A sufficient time for every palette at or above the rapid endpoint. -/
def tvTime139 (d n : ℕ) (η : ℝ) :=
  max (timeCoefficient d) ((d:ℝ)+1) * n * log ((n:ℝ)/η)
/-- Feasibility, connectivity and a worst-start error guarantee for every event. -/
def mixes139 (G : Network V) (d q : ℕ) : Prop :=
  Nonempty (G.State (Fin q)) ∧
  (∀ s t : G.State (Fin q), Relation.ReflTransGen (G.move univ) s t) ∧
  ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ k : ℕ, tvTime139 d (Fintype.card V) η ≤ k →
    ∀ s : G.State (Fin q), ∀ A : Finset (G.State (Fin q)),
      |G.heat^[k] (flag139 A) s - ∑ t ∈ A, G.uniform t| ≤ η
/-- Degree-based upper bound on one-step influence in the time lower bound. -/
def increase151 (d q : ℕ) : ℕ := if 2*d ≤ q then 0 else d-1
/-- After k steps every event has probability within η of uniform, from every start. -/
def tv151 (G : Network V) (q : ℕ) (η : ℝ) (k : ℕ) : Prop :=
  ∀ (x : G.State (Fin q)) (A : Finset (G.State (Fin q))),
    |G.heat^[k] (flag139 A) x - ∑ t ∈ A, G.uniform t| ≤ η
/-- First explicit lower bound for the mixing time. -/
def cost151 (n d : ℕ) : ℝ :=
  (n:ℝ) * (log n + log ((d:ℝ)-1) - log 32 - 1/16)/(2*(d:ℝ))
/-- The least total variation mixing time and its upper and lower bounds. -/
def optimum151 (G : Network V) (d q : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∃ k : ℕ,
    IsLeast {j | tv151 G q η j} k ∧
    cost151 (Fintype.card V) d < k ∧
    (Fintype.card V:ℝ)*(log (Fintype.card V)-log (32*log (Fintype.card V))-2) /
      (2*((increase151 d q:ℝ)+1)) < k ∧
    ((Fintype.card V:ℝ)-1)*log (1/((q:ℝ)/(q-1)*η)) ≤ k ∧
    k ≤ ⌈tvTime139 d (Fintype.card V) η⌉₊
/-- One start and one event witness separation from stationarity at all times. -/
def stuck152 (G : Network (Fin n)) (q : ℕ) : Prop :=
  ∃ x : G.State (Fin q), ∃ S : Finset (G.State (Fin q)), ∀ k : ℕ,
    1 - 1 / (q.factorial:ℝ) ≤ G.heat^[k] (flag139 S) x - ∑ t ∈ S, G.uniform t
/-- Isolation test in the band, with cutoff exp(−(log d)²/10). -/
def positive137 (d q : ℕ) : Prop :=
  2 ≤ q ∧ |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10 ∧
    exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q
/-- Palettes within 1/10 of the critical value in d/q. -/
def band140 (d q : ℕ) : Prop :=
  2 ≤ q ∧ |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10
/-- Rapid test in the band, with cutoff −1/q. -/
def negative140 (d q : ℕ) := band140 d q ∧ Draw84.rate d q ≤ -1/(q:ℝ)
/-- Extremal passing palettes, their spacing and the intervening tests. -/
structure endpoints140 (d a b : ℕ) : Prop where
  lower : IsGreatest {q | positive137 d q} a
  upper : IsLeast {q | negative140 d q} b
  gap : a+1 = b ∨ a+2 = b
  pos : ∀ q, band140 d q → q ≤ a → positive137 d q
  rapid : ∀ q, b ≤ q → q ≤ 2*d → Q d q
  between : a+2 = b → Draw84.BetweenTests d (a+1)
/-- The two tests leave one intervening palette. -/
def exceptional140 (d : ℕ) := ∃ a b, endpoints140 d a b ∧ a+2 = b
/-- The multiplicative growth factor given by the finite surjection count. -/
def factor153 (d q : ℕ) : ℝ :=
  (q:ℝ) * (1-1/(q:ℝ)) ^ ((d:ℝ)/2) * Results110.coverFraction d q
/-- The finite test for the largest isolated palette at a typical degree. -/
def wins153 (d q : ℕ) : Prop :=
  2 ≤ q ∧ (q:ℝ) ≤ d/(log d - 2*log (log d) + log 2) ∧ 1 < factor153 d q
/-- The last isolated palette and the onset of connectivity and optimal mixing. -/
def terminalTest153 (d a n : ℕ) (G : Network (Fin n)) : Prop :=
  IsGreatest {q : ℕ | Y115 q G ≠ 0} a ∧
  IsLeast {j : ℕ | ∀ q ≥ j, feasible140 G q ∧ linked140 G q} (a+1) ∧
  ∀ q ≥ a+1, optimum151 G d q
/-- Rapid-side condition expressed using a fraction of surjections. -/
def condition153 (d q : ℕ) : Prop :=
  let ℓ := log (d:ℝ)
  let L := ℓ - 2*log ℓ + log 2
  let r := (d:ℝ)/q
  let p₀ := coverFraction d q
  let s := log q + (d:ℝ)/2*log (1-1/(q:ℝ)) + log p₀
  2 ≤ q ∧ q ≤ 2*d ∧
    (r ≤ L-1/10 ∨ (|r-L| ≤ 1/10 ∧ 0 < p₀ ∧ s ≤ -1/(q:ℝ)))
/-- Simultaneous connectivity, functional inequalities and mixing bounds on the rapid side. -/
def rapid153 (d n : ℕ) (G : Network (Fin n)) : Prop :=
  ∀ q, condition153 d q →
    feasible140 G q ∧ linked140 G q ∧ LS G d q ∧ ET G d q ∧
    ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ k : ℕ,
      (time d n η ≤ k ∨ timeCoefficient d * n * log (n/η) ≤ k) →
      accuracy G q η k ∧ tv151 G q (η/2) k ∧ ∀ x : G.State (Fin q), half153 x k ≤ η/2
/-- Uniform accuracy of the exponential rate for all palettes passing the isolation test. -/
def isolation153 (d n : ℕ) (G : Network (Fin n)) : Prop :=
  ∀ q : ℕ, 2 ≤ q →
    |(d:ℝ)/q - (log d - 2*log (log d) + log 2)| ≤ 1/10 →
    let s := log q + (d:ℝ)/2*log (1-1/(q:ℝ)) + log (coverFraction d q)
    exp (-(log (d:ℝ))^2/10) ≤ s →
    0 < coverFraction d q ∧ Y115 q G ≠ 0 ∧
      |log (Y115 q G)/(n:ℝ) - s| < log (n:ℝ)/n
/-- Matching order of mixing time as a function of n and the error for fixed d. -/
def preciseTime153 (d n : ℕ) (G : Network (Fin n)) : Prop :=
  ∀ q, condition153 d q ∨ 2*d < q → ∀ η : ℝ, 0 < η → η ≤ 1/4 →
    ∃ k : ℕ, IsLeast {j | ∀ x : G.State (Fin q), half153 x j ≤ η} k ∧
      (n:ℝ)*log ((n:ℝ)/η)/(3*(d:ℝ)+2) ≤ k ∧ (k:ℝ) ≤ 2*tvTime139 d n η
/-- Simultaneous rapid mixing above the upper endpoint and functional inequalities through 2d. -/
def above157 {n : ℕ} (d b : ℕ) (G : Network (Fin n)) : Prop :=
  (∀ q ≥ b, mixes139 G d q ∧ optimum151 G d q) ∧
  ∀ q ≥ b, q ≤ 2*d → LS G d q ∧ ET G d q
end Overlap107
end PaperB


namespace PaperB.Overlap107
open Results110
/-- Membership in S is exactly d-regularity on the labelled vertex set Fin n. -/
def population {n : ℕ} (d : ℕ) (S : Finset (Network (Fin n))) : Prop :=
  ∀ G, G ∈ S ↔ ∀ v, (G.nb v).card = d
/-- Fraction of the labelled graphs in S that have property A. -/
def fraction {n : ℕ} (S : Finset (Network (Fin n))) (A : Network (Fin n) → Prop) : ℝ :=
  ((S.filter A).card : ℝ) / S.card
/-- The proportion of simple d-regular graphs with property A tends to one
as n tends to infinity through the sizes with even nd. -/
def withHighProbability (d : ℕ) (A : ∀ n, Network (Fin n) → Prop) : Prop :=
  ∃ S : ∀ n, Finset (Network (Fin n)), (∀ n, population d (S n)) ∧
    Tendsto (fun n => fraction (S n) (A n))
      (atTop ⊓ Filter.principal {n : ℕ | Even (n*d)}) (nhds 1)

/-- At most 2D/log D degrees up to D have an intervening palette. -/
theorem sparseExceptions {D : ℕ} (hD : 100 ≤ log (D:ℝ)) :
    (((range (D+1)).filter exceptional140).card:ℝ) ≤ 2*(D:ℝ)/log (D:ℝ) :=
  by sorry

/-- For all sufficiently large fixed degrees, the two tests give the isolated count,
functional inequalities and mixing guarantees on a single random graph. -/
theorem fixedTests :
    ∀ᶠ d : ℕ in atTop, withHighProbability d (fun n G =>
      isolation153 d n G ∧ rapid153 d n G ∧ preciseTime153 d n G) :=
  by sorry

/-- The small palettes have separate components and all large palettes mix.
The same graph has a first connected palette, even in an exceptional degree. -/
theorem connectivityWindow :
    ∀ᶠ d : ℕ in atTop, ∃ a b, endpoints140 d a b ∧
      withHighProbability d (fun n G =>
        feasible140 G a ∧
        (∀ q ≤ a, feasible140 G q → components140 G q ∧ stuck152 G q) ∧
        (∀ q ≥ ⌈(d:ℝ)/(log d - 2*log (log d) + log 2 + 1/10)⌉₊, q ≤ a →
          exp ((n:ℝ) * (exp (-(log (d:ℝ))^2/10)/2)) < Y115 q G) ∧
        above157 d b G ∧
        ∃ c : ℕ, (c = a+1 ∨ c = b) ∧
          IsLeast {q | feasible140 G q ∧ linked140 G q} c ∧
          ∀ q, feasible140 G q → (linked140 G q ↔ c ≤ q)) :=
  by sorry

/-- At a typical degree the largest palette passing the strict test is the last
isolated palette. One more colour suffices for connectivity and optimal mixing. -/
theorem firstConnected :
    ∀ᶠ d : ℕ in atTop, ¬exceptional140 d →
    ∃ a : ℕ, IsGreatest {q | wins153 d q} a ∧ withHighProbability d (fun n G =>
      terminalTest153 d a n G ∧
      IsLeast {q | feasible140 G q ∧ linked140 G q} (a+1) ∧
      ∀ q, feasible140 G q → (linked140 G q ↔ a+1 ≤ q)) :=
  by sorry

/-- The rapid conclusion holds uniformly in the growing-degree range,
with the same upper endpoint and the coefficient proportional to d³(log d)¹¹. -/
theorem growingDegrees :
    ∃ D : ℕ, 16 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, D ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
        ∃ a b, endpoints140 d a b ∧
          ∃ S : Finset (Network (Fin n)), population d S ∧
          1-ε ≤ fraction S (fun G : Network (Fin n) => above157 d b G) :=
  by sorry

end PaperB.Overlap107
