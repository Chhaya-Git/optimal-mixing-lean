module
public import Window104

@[expose] public section

/-! Uniformity in the degree across any fixed additive interval.
The graph ensemble has positive cardinality for the stated parameters. -/
noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real EnsembleY50
set_option maxHeartbeats 1600000

theorem window_success104 {w : ℝ} (hw : 0 ≤ w) : ∃ d₀ : ℕ, 16 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ (V : Type*) [Fintype V],
    Even (Fintype.card V*d) → (d:ℝ)^6*log d ≤ Fintype.card V →
    1 - 10^112*(d:ℝ)^6/Fintype.card V ≤ uniform d (fun G : Network V => rapid104 d w G) := by
  obtain ⟨d₁,_,base⟩ := joint_mixing104 hw
  obtain ⟨d₂,_,hl⟩ := large101_wide
  refine ⟨max 16 (max d₁ d₂),le_max_left _ _,?_⟩
  intro d hd V _ hm hn
  obtain ⟨h16,hr⟩ := max_le_iff.mp hd
  obtain ⟨ha,hb⟩ := max_le_iff.mp hr
  have hfail := base d ha V hm hn
  have hp : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hs : d < Fintype.card V := Nat.cast_lt (α:=ℝ) |>.mp
    ((lt_self_pow₀ hp (by decide : 1 < 6)).trans_le ((le_mul_of_one_le_right
      (by positivity) (by linarith only [(hl d hb).min] : 1 ≤ log (d:ℝ))).trans hn))
  obtain ⟨k,hk⟩ := hm
  rw [←two_mul] at hk
  have hg := EnsembleY50.positive h16 hs hk
  have hz : uniform d (fun G : Network V => rapid104 d w G) +
      uniform d (fun G : Network V => ¬rapid104 d w G) = 1 := by
    unfold uniform
    rw [← add_div,← Nat.cast_add,Finset.card_filter_add_card_filter_not,div_self hg.ne']
  exact sub_le_iff_le_add.mpr (hz.symm.le.trans (add_le_add (le_refl _) hfail))

/-- One N works for every allowed degree. This includes degrees
that neither stay fixed nor tend to infinity along the sequence. -/
theorem window_uniform104 {w : ℝ} (hw : 0 ≤ w) : ∃ d₀ : ℕ, 16 ≤ d₀ ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (V : Type*) [Fintype V],
    N ≤ Fintype.card V → ∀ d : ℕ, d₀ ≤ d → Even (Fintype.card V*d) →
    (d:ℝ)^6*log d ≤ Fintype.card V →
    1-ε ≤ uniform d (fun G : Network V => rapid104 d w G) := by
  obtain ⟨d₀,h₀,base⟩ := window_success104 hw
  refine ⟨d₀,h₀,?_⟩
  intro ε he
  let D := exp (10^112/ε)
  refine ⟨⌈10^112*D^6/ε⌉₊,?_⟩
  intro V _ hn d hd hm hsize
  have hp : 0 < D := exp_pos _
  have hN := (Nat.le_ceil (10^112*D^6/ε)).trans (Nat.cast_le (α:=ℝ) |>.mpr hn)
  have hv : (0:ℝ) < Fintype.card V := lt_of_lt_of_le (by positivity) hN
  refine le_trans (sub_le_sub_left ?_ 1) (base d hd V hm hsize)
  rw [div_le_iff₀ hv]
  rcases le_total (d:ℝ) D with h|h
  · have hb := (div_le_iff₀ he).mp hN
    rw [mul_comm ε]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 6)
      (by norm_num : (0:ℝ) ≤ 10^112)) hb
  · have hx := (div_le_iff₀ he).mp ((le_log_iff_exp_le (hp.trans_le h)).mpr h)
    linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ (d:ℝ)^6 by positivity),
      mul_le_mul_of_nonneg_left hsize he.le]

end PaperB.Redraw93
#print axioms PaperB.Redraw93.window_success104
#print axioms PaperB.Redraw93.window_uniform104

