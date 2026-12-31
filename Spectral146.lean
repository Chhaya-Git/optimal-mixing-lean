module
public import Fill146

@[expose] public section

/-! On a small skipped set, the centred adjacency bound rules out a
minimum degree as large as the reserve palette. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000

theorem residual_vertex146 {V : Type} [Fintype V] [DecidableEq V] {G : Network V}
    {a d : ℝ} {b : ℕ} (hs : Centred45.residual G d)
    (T : Finset V) (ht : T.Nonempty) (ha : 0 ≤ a) (hg : 100*d < a^2)
    (hm : d / Fintype.card V * T.card + a ≤ b) :
    ∃ x ∈ T, (G.nb x ∩ T).card < b := by
  let f (y : V) := if y ∈ T then (1:ℝ) else 0
  have hsum (U : Finset V) : (∑ y ∈ U, f y) = ((U ∩ T).card:ℝ) := by
    unfold f
    rw [← sum_filter, show U.filter (· ∈ T) = U ∩ T by ext; simp]
    simp
  have hsq (y : V) : (f y)^2 = f y := by unfold f; split <;> norm_num
  have hr := hs f
  simp only [hsq,hsum,univ_inter] at hr
  let r (x : V) := ((G.nb x ∩ T).card:ℝ) - d / Fintype.card V * T.card
  by_contra! h
  have hu : (∑ _x ∈ T, a^2) ≤ ∑ x ∈ T, (r x)^2 := by
    refine sum_le_sum fun x hx => pow_le_pow_left₀ ha ?_ _
    have hx' : (b:ℝ) ≤ (G.nb x ∩ T).card := Nat.cast_le.mpr (h x hx)
    unfold r
    linarith only [hm,hx']
  have hv := hu.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun x _ _ => sq_nonneg (r x))).trans hr)
  rw [sum_const,nsmul_eq_mul,mul_comm (T.card:ℝ)] at hv
  exact (mul_lt_mul_of_pos_right hg (Nat.cast_pos.mpr (card_pos.mpr ht))).not_ge hv

theorem spectral146 {n d k : ℕ} {G : Network (Fin n)} {ℓ : ℝ}
    (hd : (d:ℝ) = exp ℓ) (hl : 10^36 ≤ ℓ) (hn : (d:ℝ)^6 ≤ n)
    (hs : Centred45.residual G d)
    (hm : (skipped146 G k).card < 2 * ⌈(n:ℝ)/exp (ℓ/4)⌉₊) :
    ∀ T ⊆ skipped146 G k, T.Nonempty →
      ∃ x ∈ T, (G.nb x ∩ T).card < 4*⌈(exp (ℓ/4))^3⌉₊ := by
  let a := exp (ℓ/4)
  have ha : 100 < a := by
    unfold a
    linarith only [hl,add_one_le_exp (ℓ/4)]
  have ha1 : 1 ≤ a := by linarith only [ha]
  have ha0 := zero_lt_one.trans_le ha1
  have hda : (d:ℝ) = a^4 := by
    unfold a
    rw [hd,←exp_nat_mul]
    congr 1
    norm_num
    ring
  have hd1 : 1 ≤ (d:ℝ) := by rw [hda]; exact one_le_pow₀ ha1
  have hdn := (le_self_pow₀ hd1 (by decide : 6 ≠ 0)).trans hn
  have hn0 := zero_lt_one.trans_le (hd1.trans hdn)
  have hg : 100*(d:ℝ) < (a^3)^2 := by
    rw [hda,show (a^3)^2 = a^2*a^4 by ring]
    exact mul_lt_mul_of_pos_right (ha.trans_le (le_self_pow₀ ha1 (by decide : 2 ≠ 0)))
      (by positivity)
  intro T hT hne
  refine residual_vertex146 hs T hne (by positivity) hg ?_
  rw [Fintype.card_fin]
  have ht : (T.card:ℝ) < 2*((⌈(n:ℝ)/a⌉₊:ℕ):ℝ) := by
    exact_mod_cast (card_le_card hT).trans_lt hm
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)/a)
  have hm' : (d:ℝ)/n*T.card ≤ 2*a^3+2 := by
    calc
      _ ≤ (d:ℝ)/n * (2*((n:ℝ)/a+1)) :=
        mul_le_mul_of_nonneg_left (by linarith only [ht,hc]) (by positivity)
      _ = 2*a^3+2*((d:ℝ)/n) := by rw [hda]; field_simp
      _ ≤ 2*a^3+2 := by linarith only [(div_le_one hn0).mpr hdn]
  push_cast
  change _ + a^3 ≤ 4 * (⌈a^3⌉₊:ℝ)
  linarith only [hm',Nat.le_ceil (a^3),le_self_pow₀ ha1 (by decide : 3 ≠ 0),ha]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.residual_vertex146
#print axioms PaperB.Overlap107.spectral146
