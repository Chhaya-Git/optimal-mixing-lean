module
public import Powers135

@[expose] public section

/-! The explicit decay rate for the centered transition holds at
every pair of directed links, including different links. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real
set_option maxHeartbeats 1600000

theorem entry135 {q : ℕ} (hq : 2 ≤ q) {b θ : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (ha : |base116 q θ| ≤ b/2) (ht : |θ| ≤ b^2/2)
    (n : ℕ) (hn : 1 ≤ n) (i j : oriented134 (@oneN117 q)) :
    |(kernel134 q θ ^ n) i j| ≤ columnSize116 q * b^n := by
  rw [kernel_pow135 hq θ hn]
  have hi := ((one_mem117 _ _).mp (edge_allowed134 one_sym117 i)).symm
  have hj := ((one_mem117 _ _).mp (edge_allowed134 one_sym117 j)).symm
  obtain ⟨hf,hg,hk⟩ := init_size116 hq hb' (edge134 oneN117 j)
  have hc : 0 ≤ columnSize116 q := by unfold columnSize116; positivity
  have h := iter_entry116 hq hb hb' ha ht hc (init_total116 hj) hf hg hk n _ _ hi
  rwa [init_iter116 θ (edge134 oneN117 j) n hi,Complex.norm_real,Real.norm_eq_abs] at h

theorem Scale.kernel_decay135 {d q : ℕ} {ℓ r : ℝ} (H : Scale d q ℓ r) :
    ∃ b C : ℝ, 0 < b ∧ (d:ℝ)*b^2 = 1/4 ∧
      ∀ n : ℕ, 1 ≤ n → ∀ i j, |(kernel134 q (theta116 d (q-1)) ^ n) i j| ≤ C*b^n := by
  obtain ⟨b,_,hb,he,_⟩ := H.geometric116
  have hq : 2 ≤ q := le_trans (by decide) H.params134.1
  have hd : 1 ≤ (d:ℝ) := by linarith only [H.dp,H.many]
  have hp : 0 < (d:ℝ) := by linarith only [hd]
  have hx := H.qp
  have hb' : b ≤ 1 := by
    nlinarith only [le_mul_of_one_le_left (sq_nonneg b) hd,he]
  have ht : |theta116 d (q-1)| ≤ b^2/2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [H.theta116_small.1,H.theta116_small.2,he]
  have hsmall : (d:ℝ)*(4/(q:ℝ))^2 ≤ 1/16 := by
    have hr : r ≤ ℓ^2 := H.high.trans (by nlinarith only [H.lp])
    rw [H.eqn,show r*q*(4/(q:ℝ))^2 = 16*r/q by field_simp; ring]
    have h1 : 16*r/q ≤ 16*ℓ^2/q := div_le_div_of_nonneg_right
      (by linarith only [hr]) hx.le
    rw [show 16*ℓ^2/q = (4/9)*(36*ℓ^2/q) by ring] at h1
    linarith only [h1,H.theta116_small.2]
  have ha : |base116 q (theta116 d (q-1))| ≤ b/2 := by
    refine H.transitions116.2.2.trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ hp
    linarith only [hsmall,he]
  exact ⟨b,columnSize116 q,hb,he,entry135 hq hb hb' ha ht⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.entry135
#print axioms PaperB.Overlap107.Scale.kernel_decay135
