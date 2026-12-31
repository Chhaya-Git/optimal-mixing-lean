module
public import Volume134
public import Mixed134
public import Transition134

@[expose] public section

/-! The standardized covariance is determined by the two-slot law. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open MeasureTheory Filter
variable {ν : ProbabilityMeasure (space134 N)}

open Matrix

theorem centered_product134 {P : Type} [Fintype P] {w : P → ℝ}
    (hw : Law w) (x y : P → ℝ) {a b : ℝ} (ha : 0 < a)
    (hx : (∑ p, w p * x p) = a) (hy : (∑ p, w p * y p) = a)
    (hxy : (∑ p, w p * x p * y p) = a*b) :
    (∑ p, w p * ((x p-a)/√a) * ((y p-a)/√a)) = b - a := by
  have h (p : P) : w p * ((x p-a)/√a) * ((y p-a)/√a) =
      (w p*x p*y p - w p*x p*a - w p*y p*a + w p*a^2)/a := by
    rw [←mul_div_assoc (w p),div_mul_div_comm,Real.mul_self_sqrt ha.le]
    ring
  simp_rw [h]
  rw [←sum_div,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←sum_mul,←sum_mul,←sum_mul,
    hx,hy,hxy,hw.total]
  field_simp
  ring

theorem Model120.entries134 (H : Model120 N F D M μ) (hs : ∀ i j, F i j = F j i)
    (i j : reps118 N ⊕ reps118 N) :
    directedCov134 N M μ i j =
      (if i = j then 1 else 0) + ((d:ℝ)-1) *
        (if (edge134 N i).1 = (edge134 N j).1 then F (edge134 N i).2 (edge134 N j).2 else 0)
        - (d:ℝ)/M := by
  have hi := edge_allowed134 H.symm i
  have hj := edge_allowed134 H.symm j
  have hx := H.mixed134 hs _ _ hi hj
  simp only [(edge_injective134 N).eq_iff] at hx
  exact centered_product134 H.law
    (fun p => (hist115 (fun k => (p.1,p.2 k)) (edge134 N i):ℝ))
    (fun p => (hist115 (fun k => (p.1,p.2 k)) (edge134 N j):ℝ))
    (div_pos (Nat.cast_pos.mpr H.dp) H.mp)
    (H.hist_mean133 hi) (H.hist_mean133 hj) hx

theorem Model120.den134 (H : Model120 N F D M μ) (hp : peaks118 N μ)
    (hd : damped119 N μ) (hs : ∀ i j, F i j = F j i) :
    (constant134 N M μ)^2 * denominator134 N F d M = 2 := by
  rw [←denominator_eq134 N F d M _ (H.entries134 hs)]
  exact H.volume134 hp hd

end PaperB.Overlap107
#print axioms PaperB.Overlap107.centered_product134
#print axioms PaperB.Overlap107.Model120.entries134
#print axioms PaperB.Overlap107.Model120.den134
