module
public import Integrate111

@[expose] public section

/-! The covering problem separated from the entropy calculation. The
initial cost and the derivative remainder share one explicit budget. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


def base111 (d : ℕ) (t : Cell q → ℝ) (b : Cell q) :=
  -(d:ℝ)*(lineRow t b.1 + lineCol t b.2 - lineRow t b.1 * lineCol t b.2)

def slope111 (d : ℕ) (t : Cell q → ℝ) (b : Cell q) :=
  (d:ℝ)*(t b - lineRow t b.1 * lineCol t b.2)

def PathInput111 (d : ℕ) (a : Cell q) (t : Cell q → ℝ) : Prop :=
  ∃ (D : Finset (Cell q)) (F G : ℝ → ℝ) (e : ℝ),
    (∀ b ∈ D, GoodCell t (tol q) b) ∧
    F 1 = log (chance (d:=d) (valid a) t / (Draw84.p d (q-1))^2) ∧
    F 0 + e ≤ tol q/q * ((largeCells t).card:ℝ) +
      (tol q * Mzero a t + √q * deltaSq t) ∧
    ContinuousOn F (Set.Icc 0 1) ∧
    (∀ u ∈ Set.Ioo (0:ℝ) 1, HasDerivAt F (G u) u) ∧
    (∀ u ∈ Set.Ioo (0:ℝ) 1, G u ≤ (1+tol q)*
      (∑ b ∈ D, exp (base111 d t b + u*slope111 d t b)*slope111 d t b) + e)

theorem covers111 (h : ∀ {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ},
    Profile x P → Aligned x → ∀ a, 0 < cell x a → hsrc x P a < 1/√q →
    PathInput111 d a (tilted x P a)) : Covers d q := by
  intro x P D ha a hp hh
  let t := tilted x P a
  obtain ⟨S,F,G,e,hg,he,hb,hc,hd,hr⟩ := h D ha a hp hh
  refine ⟨S,hg,?_⟩
  have ht : 0 ≤ tol q := by unfold tol; positivity
  have hi := integrate111 S (base111 d t) (slope111 d t) (by positivity) hc hd hr
  have hs (b : Cell q) :
      exp (base111 d t b + slope111 d t b) = keepExp d t b := by
    unfold base111 slope111 keepExp
    congr 1
    ring
  simp_rw [hs] at hi
  have heq : F 1 = gain x P a := he
  rw [←heq]
  unfold costs
  dsimp only [t] at hi
  linarith only [hi,hb]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.covers111

