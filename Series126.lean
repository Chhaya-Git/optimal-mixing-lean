module
public import Pascal126

@[expose] public section

/-! The truncated factorial-moment inversion and its planted Poisson law. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset Filter

def limit126 (x : ℕ) (a C : ℝ) (s : ℕ) : ℝ :=
  ∑ m ∈ range (s+1), ((-1:ℝ)^m / ((x.factorial:ℝ)*m.factorial)) * (C * a^(x+m))

theorem series126 (x : ℕ) (a C : ℝ) :
    Tendsto (limit126 x a C) atTop (nhds (C * pois125 a x)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (-a)).mul_left (C * a^x / x.factorial)
  rw [←Real.exp_eq_exp_ℝ,show C*a^x/x.factorial * exp (-a) = C * pois125 a x by
    unfold pois125; ring] at h
  have hs : HasSum (fun m : ℕ =>
      ((-1:ℝ)^m / ((x.factorial:ℝ)*m.factorial)) * (C * a^(x+m))) (C * pois125 a x) := by
    refine h.congr_fun fun m => ?_
    rw [pow_add,show -a = (-1:ℝ)*a by ring,mul_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  exact hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem planted126 (a t : ℕ → ℝ) {k : ℕ} (x : Fin k → ℕ) :
    law125 (fun i => a i * (1+t i)) x = law125 a x * tilt125 a t x := by
  rw [law125,law125,tilt125,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [pois125,pois125,ratio125,mul_pow,
    show -(a i.val * (1+t i.val)) = -a i.val + -(a i.val*t i.val) by ring,exp_add]
  ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.series126
#print axioms PaperB.Overlap107.planted126
