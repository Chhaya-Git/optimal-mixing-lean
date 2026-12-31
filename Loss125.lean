module
public import Cells125

@[expose] public section

/-! Finite partition estimates pass to limits by evaluating the ordinary and weighted masses of each cell. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {I : Type} {S : Finset I} {a B : ℝ} {p r : I → ℝ}
variable {ι : Type} {l : Filter ι} {U : ι → ℝ} {P Q : ι → I → ℝ}

def loss125 (a B : ℝ) (p q r : I → ℝ) (S : Finset I) :=
  (1 - ∑ i ∈ S, p i) + 2*a * (∑ i ∈ S, p i / r i) +
    (B + ∑ i ∈ S, (p i * (r i)^2 - 2 * q i * r i)) / a^2

def err125 (a B b c d : ℝ) := (1-b) + 2*a*c + (B-d)/a^2

theorem exact_loss125 (a B : ℝ) (p r : I → ℝ) (S : Finset I) :
    loss125 a B p (fun i => p i * r i) r S =
      err125 a B (∑ i ∈ S, p i) (∑ i ∈ S, p i/r i) (∑ i ∈ S, p i*(r i)^2) := by
  have h (i : I) : p i * (r i)^2 - 2*(p i*r i)*r i = -(p i*(r i)^2) := by ring
  simp only [loss125,err125,h,sum_neg_distrib,sub_eq_add_neg]

theorem loss_limit125 (a : ℝ) (S : Finset I) (hB : Tendsto U l (nhds B))
    (hP : ∀ i, Tendsto (fun n => P n i) l (nhds (p i)))
    (hQ : ∀ i, Tendsto (fun n => Q n i) l (nhds (p i*r i))) :
    Tendsto (fun n => loss125 a (U n) (P n) (Q n) r S) l
      (nhds (err125 a B (∑ i ∈ S, p i) (∑ i ∈ S, p i/r i)
        (∑ i ∈ S, p i*(r i)^2))) := by
  rw [←exact_loss125]
  unfold loss125
  exact ((tendsto_const_nhds.sub (tendsto_finsetSum S fun i _ => hP i)).add
    (tendsto_const_nhds.mul (tendsto_finsetSum S fun i _ => (hP i).div_const _))).add
    ((hB.add (tendsto_finsetSum S fun i _ =>
      ((hP i).mul_const _).sub (((hQ i).const_mul _).mul_const _))).div_const _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.exact_loss125
#print axioms PaperB.Overlap107.loss_limit125
