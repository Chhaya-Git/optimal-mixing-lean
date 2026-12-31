module
public import DyadicGrid97

@[expose] public section

noncomputable section
namespace PaperB.Redraw93
open Real

private lemma log_power97 {ℓ : ℝ} (hl : 10^36 ≤ log ℓ) (hp : 0 < ℓ)
    (k : ℕ) (hk : k ≤ 100) : (log ℓ)^k ≤ ℓ := by
  have hl' : 0 < log ℓ := by linarith only [hl]
  have h := MarginU50.power hl hk
  rw [exp_log hp] at h
  exact (le_mul_of_one_le_left (by positivity) (by norm_num)).trans h

private lemma lower_grid97 {ℓ D : ℝ} (hp : 0 < ℓ) (hl : 10^36 ≤ log ℓ)
    (hD : 1 ≤ D) (hbig : (80*D)^2 ≤ log ℓ) {N j : ℕ} (hn : ((2:ℝ)^N)^2 ≤ ℓ)
    (hj : j ≤ N) : 80*log ℓ ≤ 1/((2:ℝ)^j * (D/ℓ)) := by
  have hD' := zero_lt_one.trans_le hD
  have h1 : ((2:ℝ)^j)^2 ≤ ℓ :=
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) 2).trans hn
  have h2 : (80*D)^2 * (log ℓ)^2 ≤ ℓ := by
    refine (mul_le_mul_of_nonneg_right hbig (sq_nonneg _)).trans ?_
    rw [← pow_succ']
    exact log_power97 hl hp 3 (by decide)
  have h3 : 80*log ℓ * 2^j * D ≤ ℓ := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hp.le
    calc
      _ = ((80*D)^2 * (log ℓ)^2) * ((2:ℝ)^j)^2 := by ring
      _ ≤ ℓ * ℓ := mul_le_mul h2 h1 (sq_nonneg _) hp.le
      _ = _ := (sq _).symm
  rw [le_div_iff₀ (by positivity), ← mul_div_assoc, ← mul_div_assoc, div_le_one hp]
  exact (by convert h3 using 1; ring)

private lemma last_large97 {ℓ c : ℝ} (hp : 0 < ℓ) (hl : 10^36 ≤ log ℓ)
    (hc : 0 < c) (hbig : 80/c ≤ log ℓ) : 80*log ℓ ≤ c*ℓ := by
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hbig)
    (by linarith only [hl] : 0 ≤ log ℓ)
  have h' := mul_le_mul_of_nonneg_left (log_power97 hl hp 2 (by decide)) hc.le
  linarith only [h,h']

private lemma cost97 {ℓ D : ℝ} (hl : 1 ≤ ℓ) (hD : 1 ≤ D) :
    5*(D/ℓ)+2/ℓ^13 ≤ 14*D/(2*ℓ) := by
  have hp := zero_lt_one.trans_le hl
  have ht : 2/ℓ^13 ≤ 2/ℓ :=
    div_le_div_of_nonneg_left (by norm_num) hp (le_self_pow₀ hl (by decide : 13 ≠ 0))
  apply (add_le_add le_rfl ht).trans
  field_simp
  linarith only [hD]

/-- For fixed B and D, the same constant c works for every sufficiently
large ℓ. The bound on the squared last dyadic multiplier keeps every
list-size test above the coupon cutoff. -/
theorem dyadic97 (B D : ℝ) (hD : 1 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℝ, ∀ ℓ : ℝ, L ≤ ℓ →
      ∃ P : Ladder96 ℓ B, P.last = c*ℓ ∧ P.v = D/ℓ ∧
        (∀ j ≤ P.N, 1/((2:ℝ)^j)^50 ≤ P.a j) ∧ (2:ℝ)^P.N ≤ ℓ := by
  let H := 14*D
  let a := exp (-(B+10+4*(2*H)))/4
  have ha : 0 < a := by unfold a; positivity
  let K := 1/a
  have hK : 0 < K := by unfold K; positivity
  let c := min a (exp (-(B+10+4*(2*K)))/4)
  have hc : 0 < c := lt_min ha (by positivity)
  let L := max ((2:ℝ)^50) (exp (max (10^36) (max ((80*D)^2) (80/c))))
  refine ⟨c,hc,L,?_⟩
  intro ℓ hℓ
  have hb := (le_max_left _ _).trans hℓ
  have hp : 0 < ℓ := lt_of_lt_of_le (by positivity) hb
  have hl : 1 ≤ ℓ := by linarith only [hb]
  have hh := log_le_log (exp_pos _) ((le_max_right _ _).trans hℓ)
  rw [log_exp] at hh
  obtain ⟨hlog, hrest⟩ := max_le_iff.mp hh
  obtain ⟨hbig, hfinal⟩ := max_le_iff.mp hrest
  obtain ⟨N,he,hn⟩ := dyadic_depth hb
  have hn' : (2:ℝ)^N ≤ ℓ :=
    (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by decide : 2 ≠ 0)).trans hn
  have hlast := last_large97 hp hlog hc hfinal
  have horder : c*ℓ ≤ a*ℓ := mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le
  have hD' := zero_lt_one.trans_le hD
  have hfirst : 2 ≤ a*ℓ := by linarith only [hlast,horder,hlog]
  have hwide : ℓ ≤ K*(a*ℓ) := by
    unfold K
    rw [← mul_assoc, one_div, inv_mul_cancel₀ ha.ne', one_mul]
  have hf : 2*(a*ℓ) ≤ ℓ*exp (-(B+10+4*(2*H)))/2 := by
    unfold a
    exact le_of_eq (by ring)
  have he' : 2*(c*ℓ) ≤ ℓ*exp (-(B+10+4*(2*K)))/2 := by
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_right a (exp (-(B+10+4*(2*K)))/4)) hp.le)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    ring
  let P : Ladder96 ℓ B := {
    N := N
    v := D/ℓ
    a := dyadic_fraction ℓ
    H := H
    K := K
    first := a*ℓ
    last := c*ℓ
    count := (dyadic_count N).trans hn'
    pos := div_pos hD' hp
    cutoff := fun _ hj => lower_grid97 hp hlog hD hbig hn hj
    minfrac := fun j _ => dyadic_min hl j
    decay := fun _ hj => dyadic_decay hl hn hj.le
    endfrac := dyadic_end hl he
    cost := cost97 hl hD
    Hge := by unfold H; linarith only [hD]
    Kge := hK.le
    first_big := hfirst
    wide := hwide
    first_mean := hf
    last_mean := he'
    last_big := hlast
    order := horder }
  exact ⟨P,rfl,rfl,fun j _ => le_max_left _ _,hn'⟩

end PaperB.Redraw93

#print axioms PaperB.Redraw93.dyadic97
