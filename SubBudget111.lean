module
public import Subset111
public import Concrete111

@[expose] public section

/-! The required rows and columns may be chosen for each source. Their
coverage probability may exceed the reference at independence, so its
signed initial cost must remain in the derivative budget. -/
noncomputable section
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : Cell q → (Fin d → Cell q) → ℝ}
variable {a : Cell q} {t : Cell q → ℝ} {I J : Finset (Fin q)}

def subsetRatio111 (d : ℕ) (I J : Finset (Fin q)) (t : Cell q → ℝ) (u : ℝ) :=
  log (chance (d:=d) (cover111 I J) (mix111 t u)) - log ((Draw84.p d (q-1))^2)

def subsetSlope111 (d : ℕ) (I J : Finset (Fin q)) (t : Cell q → ℝ) (u : ℝ) :=
  marked111 (d:=d) (cover111 I J) t u / chance (d:=d) (cover111 I J) (mix111 t u)

theorem subset_deriv111 {u : ℝ} (h : 0 < chance (d:=d) (cover111 I J) (mix111 t u)) :
    HasDerivAt (subsetRatio111 d I J t) (subsetSlope111 d I J t u) u :=
  ((marked_deriv111 (d:=d) (cover111 I J) t u).log h.ne').sub_const _

def SubsetBudget111 (d : ℕ) (a : Cell q) (t : Cell q → ℝ) : Prop :=
  ∃ I J : Finset (Fin q), I ⊆ univ.erase a.1 ∧ J ⊆ univ.erase a.2 ∧
    ∃ S : Finset (Cell q), (∀ b ∈ S, GoodCell t (tol q) b) ∧
      ∀ u ∈ Set.Ioo (0:ℝ) 1, subsetSlope111 d I J t u + subsetRatio111 d I J t 0 ≤
        (1+tol q) * (∑ b ∈ S, exp (base111 d t b + u*slope111 d t b)*slope111 d t b)
          + price111 a t

theorem Profile.gain_le_subset111 (D : Profile x P) (ha : 0 < cell x a)
    (hI : I ⊆ univ.erase a.1) (hJ : J ⊆ univ.erase a.2) :
    gain x P a ≤ subsetRatio111 d I J (tilted x P a) 1 := by
  have ht : Law (tilted x P a) := tilt_law (freq_law (D.law a ha) D.len) (D.positive_ref ha)
  rw [gain,log_div (D.hit_pos a ha).ne' (pow_ne_zero 2 D.p_pos.ne'),subsetRatio111]
  exact sub_le_sub (log_le_log (D.hit_pos a ha) (cover_endpoint111 ht hI hJ)) le_rfl

/-- Shift the subset path down by its excess at the right endpoint.
The derivative is unchanged, and the drop can only help the initial bound. -/
theorem Profile.of_subset111 (D : Profile x P) (ha : 0 < cell x a)
    (h : SubsetBudget111 d a (tilted x P a)) : PathInput111 d a (tilted x P a) := by
  obtain ⟨I,J,hI,hJ,S,hS,hb⟩ := h
  let t := tilted x P a
  let L := subsetRatio111 d I J t
  let c := gain x P a - L 1
  have hc : c ≤ 0 := sub_nonpos.mpr (D.gain_le_subset111 ha hI hJ)
  have hd (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun v => L v + c) (subsetSlope111 d I J t u) u :=
    (subset_deriv111 (D.cover_path_pos111 ha hI hJ hu)).add_const _
  refine ⟨S,fun u => L u + c,subsetSlope111 d I J t,price111 a t - L 0,hS,?_,?_,?_,?_,?_⟩
  · change L 1 + (gain x P a - L 1) = gain x P a
    exact add_sub_cancel _ _
  · change L 0 + c + (price111 a t - L 0) ≤ price111 a t
    linarith only [hc]
  · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
  · exact fun u hu => hd u (Set.Ioo_subset_Icc_self hu)
  · intro u hu
    dsimp only [t,L]
    linarith only [hb u hu]

def SubsetSlopeHypothesis (d q : ℕ) : Prop :=
  ∀ {x : Fin q → Fin q → ℝ} {P : Cell q → (Fin d → Cell q) → ℝ},
    Profile x P → Aligned x → ∀ a, 0 < cell x a → hsrc x P a < 1/√q →
      tilted x P a ≠ product111 (tilted x P a) → SubsetBudget111 d a (tilted x P a)

theorem subset_covers111 (h : SubsetSlopeHypothesis d q) : Covers d q := by
  apply covers111
  intro x P D hx a ha hh
  by_cases ht : tilted x P a = product111 (tilted x P a)
  · exact D.of_derivative111 ha (product_budget111 D ha ht)
  exact D.of_subset111 ha (h D hx a ha hh ht)

theorem Profile.rate_subset111 (D : Profile x P) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q) (h : SubsetSlopeHypothesis d q) :
    phi x P ≤ 2*Draw84.rate d q ∧ (phi x P = 2*Draw84.rate d q → Independent x P) :=
  D.rate109 hl hb hs (subset_covers111 h)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.subset_deriv111
#print axioms PaperB.Overlap107.Profile.gain_le_subset111
#print axioms PaperB.Overlap107.Profile.of_subset111
#print axioms PaperB.Overlap107.subset_covers111
#print axioms PaperB.Overlap107.Profile.rate_subset111
