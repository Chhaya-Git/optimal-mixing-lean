module
public import JSMain157

@[expose] public section
noncomputable section
open scoped Classical
open Real Finset Filter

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

private theorem byCounting {d : ℕ} {A : ∀ n, Network (Fin n) → Prop}
    (p : likely137 d A) : withHighProbability d A :=
  ⟨fun n => EnsembleY50.ensemble (Fin n) d, fun _ _ => EnsembleY50.mem, p⟩


/-- At most 2D/log D degrees up to D have an intervening palette. -/
theorem sparseExceptions {D : ℕ} (hD : 100 ≤ log (D:ℝ)) :
    (((range (D+1)).filter exceptional140).card:ℝ) ≤ 2*(D:ℝ)/log (D:ℝ) :=
  density140 hD

/-- For all sufficiently large fixed degrees, the two tests give the isolated count,
functional inequalities and mixing guarantees on a single random graph. -/
theorem fixedTests :
    ∀ᶠ d : ℕ in atTop, withHighProbability d (fun n G =>
      isolation153 d n G ∧ rapid153 d n G ∧ preciseTime153 d n G) :=
  main153.1.mono fun _ h => byCounting h.2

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
  transition157.mono fun _ h => by
    obtain ⟨a,b,e,p⟩ := h
    exact ⟨a,b,e,byCounting p⟩

/-- At a typical degree the largest palette passing the strict test is the last
isolated palette. One more colour suffices for connectivity and optimal mixing. -/
theorem firstConnected :
    ∀ᶠ d : ℕ in atTop, ¬exceptional140 d →
    ∃ a : ℕ, IsGreatest {q | wins153 d q} a ∧ withHighProbability d (fun n G =>
      terminalTest153 d a n G ∧
      IsLeast {q | feasible140 G q ∧ linked140 G q} (a+1) ∧
      ∀ q, feasible140 G q → (linked140 G q ↔ a+1 ≤ q)) :=
  first157.mono fun _ h hn => by
    obtain ⟨a,e,p⟩ := h hn
    exact ⟨a,e,byCounting p⟩

/-- The rapid conclusion holds uniformly in the growing-degree range,
with the same upper endpoint and the coefficient proportional to d³(log d)¹¹. -/
theorem growingDegrees :
    ∃ D : ℕ, 16 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,
      N ≤ n → ∀ d : ℕ, D ≤ d → Even (n*d) → (d:ℝ)^6*log d ≤ n →
        ∃ a b, endpoints140 d a b ∧
          ∃ S : Finset (Network (Fin n)), population d S ∧
          1-ε ≤ fraction S (fun G : Network (Fin n) => above157 d b G) :=
  by
    obtain ⟨D,hD,p⟩ := growing157
    refine ⟨D,hD,fun ε hε => ?_⟩
    obtain ⟨N,hN⟩ := p ε hε
    refine ⟨N,fun n hn d hd hev hsize => ?_⟩
    obtain ⟨a,b,e,r⟩ := hN n hn d hd hev hsize
    exact ⟨a,b,e,EnsembleY50.ensemble (Fin n) d,fun _ => EnsembleY50.mem,r⟩

end PaperB.Overlap107

#print axioms PaperB.Overlap107.sparseExceptions
#print axioms PaperB.Overlap107.fixedTests
#print axioms PaperB.Overlap107.connectivityWindow
#print axioms PaperB.Overlap107.firstConnected
#print axioms PaperB.Overlap107.growingDegrees
