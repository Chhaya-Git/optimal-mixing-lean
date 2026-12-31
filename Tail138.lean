module
public import Variation138
public import Split138
public import Cut138
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-! The product for simple graphs starts with the triangle count. Its
independence from the strictly positive remaining product gives variation. -/
noncomputable section
namespace PaperB.Overlap107
open MeasureTheory ProbabilityTheory

def cycleFactor138 (d q j n : ℕ) := ratio125 (means125 d j) (biases125 d q j) n

def tail138 (d q j : ℕ) (x : ℕ → ℕ) := ∏' i, cycleFactor138 d q (i+j) (x i)

def limit138 {Ω : Type} (d q : ℕ) (X : ℕ → Ω → ℕ) (ω : Ω) :=
  factor138 d q * tail138 d q 2 (fun i => X (i+2) ω)

theorem measurable_tail138 (d q j : ℕ) : Measurable (tail138 d q j) :=
  Measurable.tprod (f := fun i (x : ℕ → ℕ) => cycleFactor138 d q (i+j) (x i))
    (fun i => (measurable_of_countable _).comp (measurable_pi_apply i))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℕ} {d q : ℕ} {ℓ r : ℝ}

theorem measurable_limit138 (d q : ℕ) (hm : ∀ i, Measurable (X i)) :
    Measurable (limit138 d q X) :=
  measurable_const.mul ((measurable_tail138 d q 2).comp (Measurable.of_eval fun i => hm (i+2)))

theorem Scale.factor_pos138 (H : Scale d q ℓ r) : 0 < factor138 d q :=
  mul_pos H.first134_pos (Real.exp_pos _)

theorem Scale.means_pos138 (H : Scale d q ℓ r) (i : ℕ) : 0 < means125 d i := by
  have hd : (1:ℝ) < d := by exact_mod_cast (show 1 < d by have := H.params134; omega)
  unfold means125 cycleMean116
  exact div_pos (pow_pos (sub_pos.mpr hd) _) (by positivity)

theorem split_limit138 (d q : ℕ) (x : ℕ → ℕ)
    (hx : HasProd (fun i => cycleFactor138 d q (i+3) (x (i+3)))
      (tail138 d q 3 (fun i => x (i+3)))) :
    tail138 d q 2 (fun i => x (i+2)) =
      cycleFactor138 d q 2 (x 2) * tail138 d q 3 (fun i => x (i+3)) :=
  (HasProd.zero_mul (f := fun i => cycleFactor138 d q (i+2) (x (i+2))) hx).tprod_eq

theorem Scale.nonconstant138 (H : Scale d q ℓ r)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hx : ∀ i n, μ.real {ω | X i ω = n} = pois125 (means125 d i) n)
    (hp : ∀ᵐ ω ∂μ, HasProd (fun i => cycleFactor138 d q (i+3) (X (i+3) ω))
      (tail138 d q 3 (fun i => X (i+3) ω)) ∧ 0 < tail138 d q 3 (fun i => X (i+3) ω))
    (c : ℝ) : ¬ ∀ᵐ ω ∂μ, limit138 d q X ω = c := by
  let Y := fun ω => tail138 d q 3 (fun i => X (i+3) ω)
  have hY : Measurable Y :=
    (measurable_tail138 d q 3).comp (Measurable.of_eval fun i => hm (i+3))
  have hiY : IndepFun (X 2) Y μ :=
    (split_tail138 hm hi (by decide : 2 < 3)).comp measurable_id (measurable_tail138 d q 3)
  intro he
  apply variation138 (hm 2) (hx 2) (H.means_pos138 2) H.triangle138 hY hiY
    (hp.mono fun _ h => h.2) (c / factor138 d q)
  filter_upwards [hp,he] with ω hω heω
  rw [limit138,split_limit138 d q (fun i => X i ω) hω.1] at heω
  exact (eq_div_iff H.factor_pos138.ne').mpr ((mul_comm _ _).trans heω)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.measurable_tail138
#print axioms PaperB.Overlap107.measurable_limit138
#print axioms PaperB.Overlap107.Scale.factor_pos138
#print axioms PaperB.Overlap107.Scale.means_pos138
#print axioms PaperB.Overlap107.split_limit138
#print axioms PaperB.Overlap107.Scale.nonconstant138
