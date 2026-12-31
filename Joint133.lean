module
public import Main132

@[expose] public section

/-! Encode a symmetric fluctuation by a complex weight on each vertex,
retaining the exact Fourier constraint for the signed return. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1600000
variable {C V : Type} [Fintype C] [Fintype V] {d m : ℕ}

def symmetricStep133 (N : C → Finset C) (M : ℝ) (p : marked118 C d) (b : reps118 N) : ℝ :=
  ((hist115 (fun i => (p.1,p.2 i)) b.val : ℝ) +
    hist115 (fun i => (p.1,p.2 i)) b.val.swap - 2*(d:ℝ)/M) / Real.sqrt (2*(d:ℝ)/M)

def wave133 (N : C → Finset C) (M : ℝ) (p : marked118 C d) (t : reps118 N → ℝ) :=
  ∑ b, t b * symmetricStep133 N M p b

omit [Fintype C] in
theorem total_hist133 (f : V → marked118 C d) (a : C × C) :
    (∑ v, (hist115 (fun i => ((f v).1,(f v).2 i)) a : ℝ)) =
      (hist115 (ports115 f) a : ℝ) := by
  unfold hist115
  rw [←sum_boole,Fintype.sum_prod_type]
  simp only [←sum_boole,ports115]
  refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
  split <;> rename_i h <;> simp [h]

theorem total_step133 (N : C → Finset C) (M : ℝ) (f : V → marked118 C d) (b : reps118 N) :
    (∑ v, symmetricStep133 N M (f v) b) =
      ((hist115 (ports115 f) b.val : ℝ) + hist115 (ports115 f) b.val.swap -
        (Fintype.card V:ℝ)*(2*(d:ℝ)/M)) / Real.sqrt (2*(d:ℝ)/M) := by
  simp only [symmetricStep133,←sum_div,sum_sub_distrib,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,total_hist133,mul_div_assoc]

theorem wave_sum133 (N : C → Finset C) (M : ℝ) (f : V → marked118 C d)
    (t : reps118 N → ℝ) :
    (∑ v, wave133 N M (f v) (fun b => t b / Real.sqrt (Fintype.card V))) =
      ∑ b, t b * ((∑ v, symmetricStep133 N M (f v) b) / Real.sqrt (Fintype.card V)) := by
  unfold wave133
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [←mul_sum]
  ring

theorem fourier133 (hm : Fintype.card V*d < m) (N : C → Finset C) (M : ℝ)
    (μ : marked118 C d → ℝ) (t : reps118 N → ℝ) :
    (∑ f : V → marked118 C d, if returns118 N f then
      (iid118 μ f:ℂ) * Complex.exp (Complex.I * ∑ v, (wave133 N M (f v) t:ℂ)) else 0) =
    (∑ a : reps118 N → Fin m,
      polynomial119 N (fun p => (μ p:ℂ) * Complex.exp (Complex.I * (wave133 N M p t:ℂ)))
        (fun b => root119 m (a b)) ^ Fintype.card V) /
      (m:ℂ)^Fintype.card (reps118 N) := by
  rw [←fourier119 hm]
  refine sum_congr rfl fun f _ => ?_
  split
  · rw [iid118,Complex.ofReal_prod,mul_sum,Complex.exp_sum,prod_mul_distrib]
  rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.total_hist133
#print axioms PaperB.Overlap107.total_step133
#print axioms PaperB.Overlap107.wave_sum133
#print axioms PaperB.Overlap107.fourier133
