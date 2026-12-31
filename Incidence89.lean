module
public import Centred45
public import Product88

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real
variable {V : Type*} [Fintype V]

/-- Count directed incidences even when the source and target sets overlap. -/
def arcs (G : Network V) (Y B : Finset V) : ℝ :=
  ∑ z ∈ Y, ((G.nb z ∩ B).card:ℝ)

omit [Fintype V] in
theorem arcs_symmetric (G : Network V) (Y B : Finset V) :
    arcs G Y B = arcs G B Y := by
  have count (Y B : Finset V) :
      arcs G Y B = ∑ z ∈ Y, ∑ x ∈ B, if x ∈ G.nb z then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro z _
    rw [← sum_filter, show B.filter (· ∈ G.nb z) = G.nb z ∩ B by ext; simp [and_comm]]
    simp
  rw [count, count, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by simp only [G.sym x z]

theorem arcs_full_aux (G : Network V) (d : ℕ)
    (reg : ∀ z, (G.nb z).card = d) (B : Finset V) :
    arcs G univ B = (d:ℝ)*B.card := by
  rw [arcs_symmetric,arcs]
  simp [reg,mul_comm]

private def test (S : Finset V) (x : V) : ℝ := if x ∈ S then 1 else 0

omit [Fintype V] in
private theorem test_sum (S T : Finset V) :
    ∑ x ∈ T, test S x = ((T ∩ S).card:ℝ) := by
  unfold test
  rw [← sum_filter, show T.filter (· ∈ S) = T ∩ S by ext; simp]
  simp

private theorem test_sq (S : Finset V) :
    ∑ x, (test S x)^2 = (S.card:ℝ) := by
  have ht (x : V) : (test S x)^2 = test S x := by unfold test; split <;> norm_num
  simp only [ht, test_sum, univ_inter]

theorem arcs_upper (G : Network V) (d : ℕ) (spec : Spectral45.bilinear G d)
    (A B : Finset V) :
    arcs G A B ≤ 10*sqrt d*sqrt B.card*sqrt A.card +
        (d:ℝ)/Fintype.card V*B.card*A.card := by
  have hpos (S : Finset V) (x : V) : 0 ≤ test S x := by unfold test; split <;> simp
  have h := spec (test B) (test A) (hpos B) (hpos A)
  simp only [test_sq, test_sum, univ_inter] at h
  rw [show arcs G A B = ∑ x, test A x * ((G.nb x ∩ B).card:ℝ) by
    simp only [test, ite_mul, one_mul, zero_mul]
    rw [← sum_filter, show univ.filter (· ∈ A) = A by ext; simp]; rfl]
  exact h

def fractionOf (B : Finset V) : ℝ := B.card / (Fintype.card V:ℝ)

/-- The error is small when the complement of Y and the target B
are small. All incidences are divided by the degree only. -/
def cutError (d : ℕ) (Y B : Finset V) : ℝ :=
  10*sqrt d*sqrt B.card*sqrt (Yᶜ.card) / d

theorem arcs_lower [Nonempty V] (G : Network V) (d : ℕ) (hd : 0 < d)
    (reg : ∀ z, (G.nb z).card = d) (spec : Centred45.residual G d) (Y B : Finset V) :
    Y.card * fractionOf B - cutError d Y B ≤ arcs G Y B / d := by
  have hv : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hb := (Centred45.both G d hd'.le (fun z => by rw [reg]) spec).1
  have h := arcs_upper G d hb Yᶜ B
  have hs : arcs G Yᶜ B + arcs G Y B = (d:ℝ)*B.card := by
    rw [← arcs_full_aux G d reg B]
    exact sum_compl_add_sum Y (fun z => ((G.nb z ∩ B).card:ℝ))
  have hc : (Yᶜ.card:ℝ) + Y.card = Fintype.card V := by
    exact_mod_cast card_compl_add_card Y
  have hm : (d:ℝ)/Fintype.card V*B.card*Yᶜ.card +
      Y.card * fractionOf B * d = d * (B.card:ℝ) := by
    unfold fractionOf
    field_simp
    linear_combination (B.card:ℝ) * hc
  unfold cutError
  rw [le_div_iff₀ hd', sub_mul, div_mul_cancel₀ _ hd'.ne']
  linarith only [h,hs,hm]

end PaperB.Penalty87
#print axioms PaperB.Penalty87.arcs_upper
#print axioms PaperB.Penalty87.arcs_lower
