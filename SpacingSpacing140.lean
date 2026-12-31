module
public import SpacingRate140
public import Thinning84
public import Positive84

@[expose] public section

/- Joint source Spacing84.lean from lean84, renaming local imports for the combined replay. -/
/-! A finite version of the spacing argument for the two integer parameters. -/
noncomputable section
namespace PaperB.Draw84

/-- Here k is q−1. The last condition measures the expected number
of missed names in a length d word on k names. -/
def Room (d k : ℕ) : Prop :=
  2 ≤ k ∧ k+1 ≤ d ∧ 4 ≤ (k:ℝ)*(1-1/(k:ℝ))^d

theorem one_step {d k : ℕ} (h : Room d k) :
    2 / ((k:ℝ)+1) < rate (d+1) (k+1) - rate d (k+1) ∧
    rate d (k+1+1) - rate d (k+1) < -2 / ((k:ℝ)+1) := by
  obtain ⟨hk,hd,ha⟩ := h
  have hp : 0 < p d k := p_pos (by omega) (by omega)
  exact ⟨rate_degree_gt hk hp (p_pos (by omega) (by omega)) (p_step (by omega) d) ha,
    rate_palette_lt hk hp (p_pos (by omega) hd) (p_extra (by omega) d) ha hd⟩

theorem room_between {d k e j : ℕ} (h : Room d k)
    (he : e ≤ d) (hj : k ≤ j) (hje : j+1 ≤ e) : Room e j := by
  obtain ⟨hk,_,ha⟩ := h
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h₂ : (k:ℝ) ≤ j := by exact_mod_cast hj
  have h₃ : 0 ≤ 1-1/(k:ℝ) :=
    sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < k)).mpr h₁)
  have h₄ : 1-1/(k:ℝ) ≤ 1-1/(j:ℝ) :=
    sub_le_sub_left (one_div_le_one_div_of_le (by linarith) h₂) _
  refine ⟨by omega,hje,ha.trans ?_⟩
  exact mul_le_mul h₂
    ((pow_le_pow_of_le_one h₃ (by simp) he).trans (pow_le_pow_left₀ h₃ h₄ e))
    (pow_nonneg h₃ d) (by positivity)

private theorem increasing_steps {i j : ℕ} (h : i ≤ j) (f : ℕ → ℝ)
    (step : ∀ t, i ≤ t → t < j → f t ≤ f (t+1)) : f i ≤ f j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (ih (fun t ht hu => step t ht (by omega))).trans
                          (step j hj (by omega))

theorem degree_spacing {d e k : ℕ} (hde : d < e) (hd : k+1 ≤ d) (he : Room e k) :
    2/((k:ℝ)+1) < rate e (k+1) - rate d (k+1) := by
  have step (t : ℕ) (ht : d ≤ t) (ht' : t < e) :=
    (one_step (room_between he ht'.le (j := k) le_rfl (by omega))).1
  have h := increasing_steps hde (fun i => rate i (k+1)) (by
    intro t ht ht'
    have h₁ := step t (by omega) ht'
    have : (0:ℝ) < 2 / ((k:ℝ)+1) := by positivity
    linarith)
  linarith [step d le_rfl hde]

theorem palette_spacing {d k j : ℕ} (hkj : k < j) (hk : Room d k) (hj : j+1 ≤ d) :
    rate d (j+1) - rate d (k+1) < -2/((k:ℝ)+1) := by
  have step (t : ℕ) (ht : k ≤ t) (ht' : t < j) :=
    (one_step (room_between hk le_rfl ht (by omega))).2
  have h := increasing_steps hkj (fun i => -rate d (i+1)) (by
    intro t ht ht'
    have h₁ := step t (by omega) ht'
    have : (-2:ℝ) / ((t:ℝ)+1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith)
  linarith [step k le_rfl hkj]

/-- The enlarged undecided region on the integer lattice. -/
def Candidate (d q : ℕ) : Prop :=
  Room d (q-1) ∧ |rate d q| < 1/(q:ℝ)

private theorem no_two_degrees {d e q : ℕ} (hlt : d < e)
    (h : Candidate d q) (h' : Candidate e q) : False := by
  cases q with
  | zero => simp [Candidate,Room] at h
  | succ k =>
    have hs := degree_spacing hlt (k := k) h.1.2.1 h'.1
    have h₁ := (abs_lt.mp h.2).1
    have h₂ := (abs_lt.mp h'.2).2
    push_cast at h₁ h₂
    simp only [div_eq_mul_inv] at *; linarith

private theorem no_two_palettes {d q r : ℕ} (hlt : q < r)
    (h : Candidate d q) (h' : Candidate d r) : False := by
  cases q with
  | zero => simp [Candidate,Room] at h
  | succ k =>
    cases r with
    | zero => omega
    | succ j =>
      have hs := palette_spacing (k := k) (j := j) (by omega) h.1 h'.1.2.1
      have h₁ := (abs_lt.mp h.2).2
      have h₂ := (abs_lt.mp h'.2).1
      push_cast at h₁ h₂
      have hh : (1:ℝ) / ((j:ℝ)+1) ≤ 1 / ((k:ℝ)+1) := by
        apply one_div_le_one_div_of_le (by positivity)
        gcongr
        omega
      simp only [div_eq_mul_inv] at *; linarith

theorem unique_degree (q : ℕ) : Set.Subsingleton {d | Candidate d q} := by
  intro d hd e he
  rcases lt_trichotomy d e with h|h|h
  · exact (no_two_degrees h hd he).elim
  · exact h
  · exact (no_two_degrees h he hd).elim

theorem unique_palette (d : ℕ) : Set.Subsingleton {q | Candidate d q} := by
  intro q hq r hr
  rcases lt_trichotomy q r with h|h|h
  · exact (no_two_palettes h hq hr).elim
  · exact h
  · exact (no_two_palettes h hr hq).elim

/-- Each potential exception in a set of degrees uses a distinct palette. -/
theorem count_degrees (D Q : Finset ℕ)
    (h : ∀ d ∈ D, ∃ q ∈ Q, Candidate d q) : D.card ≤ Q.card := by
  classical
  choose! f hf hf' using h
  exact Finset.card_le_card_of_injOn f hf fun i hi j hj he => unique_degree (f j)
    (show Candidate i (f j) from he ▸ hf' i hi) (hf' j hj)

end PaperB.Draw84
#print axioms PaperB.Draw84.unique_degree
#print axioms PaperB.Draw84.unique_palette
#print axioms PaperB.Draw84.count_degrees
