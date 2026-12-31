module
public import One109

@[expose] public section

/-! The assumptions for summing retained sources need only hold where
the weight x is positive. The omitted terms have the correct sign. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ}

def couponMean (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) :=
  ∑ a ∈ sources108 x P, cell x a * Coupon x P a

def goodSources (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) (r : ℝ) :=
  ∀ a ∈ sources108 x P, 0 < cell x a →
    ColRegular (tilted x P a) a.1 r ∧ OneHit d (tilted x P a) a.1 r

theorem Profile.average109 (D : Profile x P) (H : Scale d q ℓ r) (hx : MassBound x)
    (hg : goodSources x P r) :
    (∑ a, cell x a * log (pairHit x P a / Draw84.p d (q-1))) ≤
      -(998/1000)*exp (-r)*couponMean x P + q*tinyTail d := by
  have ht : 0 ≤ (q:ℝ)*tinyTail d := mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le
  have step (a : Cell q) : cell x a * log (pairHit x P a / Draw84.p d (q-1)) ≤
      (if a ∈ sources108 x P then -(998/1000)*exp (-r)*(cell x a * Coupon x P a) else 0) +
        (q*tinyTail d)*cell x a := by
    rcases ((cell_law D.bal).nn a).eq_or_lt with ha|ha
    · simp [←ha]
    split
    · next hs =>
        obtain ⟨hm,h1⟩ := hg a hs ha
        linarith only [mul_le_mul_of_nonneg_left (D.retained_log H hx a ha hs hm h1) ha.le]
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le (D.hit_log_point a ha)).trans
        (add_nonneg le_rfl (mul_nonneg ht ha.le))
  refine (sum_le_sum (s:=univ) fun a _ => step a).trans_eq ?_
  rw [sum_add_distrib,←sum_filter,←mul_sum,←mul_sum,(cell_law D.bal).total,mul_one]
  simp [couponMean]

theorem columns109 (H : Scale d q ℓ r)
    (h : ∀ {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ},
      Profile x P → Aligned x → MassBound x → hbar x P ≤ 100*(defects x+1)/(q:ℝ)^2 →
      goodSources x P r ∧
        columnCost x r ≤ 998/1000*exp (-r)*couponMean x P + (d:ℝ)/2*hbar x P) :
    Columns d q r := by
  intro x P D ha hx hh
  obtain ⟨hg,hc⟩ := h D ha hx hh
  have ht := D.average109 H hx hg
  unfold tinyTail at ht
  linarith only [ht,hc]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Profile.average109
#print axioms PaperB.Overlap107.columns109

