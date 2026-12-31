module
public import Compare150
public import Trapped150

@[expose] public section

/-! Three separate estimates suffice below the transition band, with no total-count lower bound needed near the colourability threshold. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter Results110 EnsembleY50
variable {d q n a b : ℕ} {A δ γ : ℝ}

def coreZone150 (d q : ℕ) : Prop :=
  2 ≤ q ∧ log (d:ℝ)+10 ≤ (d:ℝ)/q ∧ (d:ℝ)/q ≤ 2*log (q:ℝ)

def saving150 (c : ℝ) (d q : ℕ) : Prop :=
  ∀ r : ℝ, allRate148 d q - c*penalty150 d q < r →
    ∀ᶠ n in evenSizes115 d, graphMean115 d (bad150 q n) ≤ exp ((n:ℝ)*r)

def plentiful150 (d q : ℕ) : Prop :=
  ∀ r : ℝ, r < allRate148 d q →
    likely137 d (fun n G => exp ((n:ℝ)*r) ≤ number148 (total150 q) n G)

theorem saved150 {c r : ℝ} (h : saving150 c d q)
    (hr : allRate148 d q - c*penalty150 d q < r) :
    Tendsto (fun n : ℕ => exp (-(n:ℝ)*r) * graphMean115 d (bad150 q n))
      (evenSizes115 d) (nhds 0) := by
  obtain ⟨a,ha,hb⟩ := exists_between hr
  have he : Tendsto (fun n : ℕ => exp (-((n:ℝ)*(r-a)))) atTop (nhds 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hb)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (he.mono_left (evenSizes115.le d))
  · refine Eventually.of_forall fun n => mul_nonneg (exp_pos _).le ?_
    exact sum_nonneg fun _ _ => uniform_nn115 _ _
  filter_upwards [h a ha] with n hn
  refine (mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans_eq ?_
  rw [←exp_add]
  congr 1
  ring

theorem core_zone150 {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, coreZone150 d q → saving150 c d q →
    ((d:ℝ) ≤ (2*(q:ℝ)-1)*log q - 2 → plentiful150 d q) →
    likely137 d (fun _ G => feasible140 G q → components140 G q) := by
  filter_upwards [wins150 hc,eventually_gt_atTop 0] with d hw hd
  rintro q ⟨hq,hr,ht⟩ hs hm
  rcases le_total (d:ℝ) ((2*(q:ℝ)-1)*log q-2) with hl|hl
  · obtain ⟨r,ha,hb⟩ := exists_between
      (sub_lt_self (allRate148 d q) (mul_pos hc (pen_pos150 hd hq hr)))
    exact compare150 hd (saved150 hs ha) (Or.inr (hm hl r hb))
  exact compare150 hd (saved150 hs (sub_neg.mpr (hw q hq hr ht hl))) (Or.inl le_rfl)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.saved150
#print axioms PaperB.Overlap107.core_zone150
