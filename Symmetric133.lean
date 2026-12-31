module
public import Main132

@[expose] public section

/-! On exact return the quadratic contribution of a cell is the square of
its standardized symmetrized count divided by four. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000

variable {C V : Type} [Fintype C] [Fintype V] {d : ℕ} {N : C → Finset C} {M : ℝ}

def sym133 (N : C → Finset C) (M : ℝ) (f : V → marked118 C d) (b : reps118 N) :=
  let u := ((d:ℝ)/M) * Fintype.card V
  ((hist115 (ports115 f) b.val:ℝ) + (hist115 (ports115 f) b.val.swap:ℝ) - 2*u) /
    Real.sqrt (2*u)

variable [Nonempty V]

theorem square_eq133 (hd : 0 < d) (hM : 0 < M) (f : V → marked118 C d)
    (hr : rev115 f) (b : reps118 N) :
    (sym133 N M f b)^2/4 =
      let u := ((d:ℝ)/M) * Fintype.card V
      u * (offset132 u (hist115 (ports115 f) b.val))^2/2 := by
  let u := ((d:ℝ)/M) * Fintype.card V
  have hu : 0 < u := by unfold u; positivity
  have he : hist115 (ports115 f) b.val.swap = hist115 (ports115 f) b.val :=
    hist_symm120 hd f hr b
  simp only [sym133,he,div_pow,offset132]
  rw [Real.sq_sqrt (show 0 ≤ 2*u by positivity)]
  unfold u
  field_simp
  ring

theorem gaussian_eq133 (hd : 0 < d) (hM : 0 < M) (f : V → marked118 C d)
    (hr : rev115 f) :
    gaussianLog132 N M f = ((Fintype.card (reps118 N):ℝ) *
        Real.log (2*Real.pi*((d:ℝ)/M*Fintype.card V))/2 - Real.log 2/2) +
      ∑ b, (sym133 N M f b)^2/4 := by
  simp only [gaussianLog132,quad132,square_eq133 hd hM f hr,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul]
  ring

theorem sym_shift133 (hd : 0 < d) (hM : 0 < M) (f : V → marked118 C d)
    (hr : rev115 f) (b : reps118 N) :
    (sym133 N M f b)^2 / 4 = ((d:ℝ)*M/2)*((Fintype.card V:ℝ) *
      (shift117 M (centre115 f) (words115 f) b.val.1 b.val.2)^2) := by
  rw [square_eq133 hd hM f hr b]
  dsimp only
  rw [offset_shift132 hd hM]
  field_simp

theorem sym_bound133 (hd : 0 < d) (hM : 0 < M) (f : V → marked118 C d)
    (hr : rev115 f) {R : ℝ} (hR : 0 ≤ R)
    (hc : close117 N M (centre115 f) (words115 f) (R/Real.sqrt (Fintype.card V)))
    (b : reps118 N) : (sym133 N M f b)^2/4 ≤ ((d:ℝ)*M/2)*R^2 := by
  rw [sym_shift133 hd hM f hr]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := (hc _ _ b.property.1).le
  have hh := (le_div_iff₀ (by positivity : 0 < Real.sqrt (Fintype.card V))).mp h
  have he := pow_le_pow_left₀ (by positivity) (hh.trans_eq (abs_of_nonneg hR).symm) 2
  rw [mul_pow,sq_abs,sq_abs,Real.sq_sqrt (Nat.cast_nonneg _),mul_comm] at he
  exact he

end PaperB.Overlap107
#print axioms PaperB.Overlap107.square_eq133
#print axioms PaperB.Overlap107.gaussian_eq133
#print axioms PaperB.Overlap107.sym_shift133
#print axioms PaperB.Overlap107.sym_bound133
