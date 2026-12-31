module
public import Main133

@[expose] public section

/-! At frequency zero the weighted return mass tends to a strictly positive real number. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C} {F : C → C → ℝ} {D M : ℝ}
  {μ : marked118 C d → ℝ}
open Filter

def mass133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) (n : ℕ) :=
  factor133 N d n M * returnMass119 (Fin n) N μ

theorem zero_transform133 (V : Type) [Fintype V] (N : C → Finset C) (M : ℝ)
    (μ : marked118 C d → ℝ) :
    transform133 V N M μ 0 = (returnMass119 V N μ:ℂ) := by
  simp [transform133,returnMass119,Complex.ofReal_sum,apply_ite Complex.ofReal]

theorem zero_char133 (N : C → Finset C) (M : ℝ) (μ : marked118 C d → ℝ) (n : ℕ) :
    characteristic133 N M μ 0 n = (mass133 N M μ n:ℂ) := by
  rw [characteristic133,zero_transform133,mass133,Complex.ofReal_mul]

theorem mass_limit133 (h : characteristicLimit133 N M μ) :
    Tendsto (mass133 N M μ) (evenSizes115 d) (nhds (target133 N M μ 0).re) := by
  refine ((Complex.continuous_re.tendsto _).comp (h 0)).congr fun n => ?_
  rw [Function.comp_apply,zero_char133,Complex.ofReal_re]

theorem Model120.positive133 (H : Model120 N F D M μ)
    (hp : peaks118 N μ) (hd : damped119 N μ) :
    0 < (target133 N M μ 0).re := by
  have := evenSizes115.infinite d
  obtain ⟨a,ha,n₀,hh⟩ := H.lower hp hd
  have h₀ : 0 < factor133 N d 1 M := exp_pos _
  refine (mul_pos h₀ ha).trans_le (ge_of_tendsto (mass_limit133 (H.limit133 hp hd)) ?_)
  filter_upwards [even_eventually125 d,
    (eventually_ge_atTop (n₀+1)).filter_mono (evenSizes115.le d)] with n he hn
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hx := hh (Fin n) (by rw [Fintype.card_fin]; omega) (by simpa using he)
  rw [Fintype.card_fin] at hx
  rw [mass133,factor_eq133 N d n M H.dp (by omega) H.mp,mul_assoc]
  exact mul_le_mul_of_nonneg_left hx h₀.le

theorem Model120.normalized133 (H : Model120 N F D M μ)
    (hp : peaks118 N μ) (hd : damped119 N μ) (t : reps118 N → ℝ) :
    Tendsto (fun n => characteristic133 N M μ t n / (mass133 N M μ n:ℂ))
      (evenSizes115 d)
      (nhds (target133 N M μ t / (↑(target133 N M μ 0).re:ℂ))) := by
  have h := H.limit133 hp hd
  exact (h t).div ((Complex.continuous_ofReal.tendsto _).comp (mass_limit133 h))
    (Complex.ofReal_ne_zero.mpr (H.positive133 hp hd).ne')

end PaperB.Overlap107
#print axioms PaperB.Overlap107.zero_transform133
#print axioms PaperB.Overlap107.zero_char133
#print axioms PaperB.Overlap107.mass_limit133
#print axioms PaperB.Overlap107.Model120.positive133
#print axioms PaperB.Overlap107.Model120.normalized133
