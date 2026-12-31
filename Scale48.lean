module
public import Graph48

@[expose] public section

/-! A sharper contraction scale for the selected rows. We bound the first
positive level by n/d using the bilinear adjacency condition, and use the
same argument for every later level. -/

noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Boundary44 Spectral45 Stationary45
namespace Scale48
set_option maxHeartbeats 1500000
variable {V : Type*} [Fintype V] {G : Network V}

lemma next (S T : V → Prop) (d D : ℝ) (hd : 2 ≤ d) (hD : 0 < D)
    (hb : bilinear G d)
    (hs : d * ((univ.filter S).card : ℝ) ≤ D * Fintype.card V)
    (ht : ∀ v, T v → 2 * D ≤ (((G.nb v).filter S).card : ℝ)) :
    D^2 * ((univ.filter T).card : ℝ) ≤ 100 * d * ((univ.filter S).card : ℝ) := by
  let f (P : V → Prop) (x : V) : ℝ := if P x then 1 else 0
  have nn P x : 0 ≤ f P x := by unfold f; split_ifs <;> norm_num
  have sq P : (∑ x, f P x ^ 2) = ((univ.filter P).card : ℝ) := by
    rw [← sum_boole]; refine sum_congr rfl fun x _ => ?_
    unfold f; split_ifs <;> norm_num
  have su P : (∑ x, f P x) = ((univ.filter P).card : ℝ) := by simp [f, sum_boole]
  have row x : (∑ y ∈ G.nb x, f S y) = (((G.nb x).filter S).card : ℝ) := by simp [f, sum_boole]
  have h := hb (f S) (f T) (nn S) (nn T)
  simp only [sq, su, row] at h
  let s : ℝ := (univ.filter S).card
  let t : ℝ := (univ.filter T).card
  have hs0 : 0 ≤ s := by positivity
  have ht0 : 0 ≤ t := by positivity
  have rank : d / (Fintype.card V:ℝ) * s ≤ D := by
    by_cases hz : (Fintype.card V:ℝ) = 0
    · rw [hz, div_zero, zero_mul]; exact hD.le
    have hn : 0 < (Fintype.card V:ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]
    exact hs
  have low : 2 * D * t ≤ ∑ x, f T x * (((G.nb x).filter S).card : ℝ) := by
    change 2 * D * ((univ.filter T).card : ℝ) ≤ _
    rw [← su, mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : T x
    · simp [f, hx, ht x hx]
    · simp [f, hx]
  have h' : D * t ≤ 10 * Real.sqrt d * Real.sqrt s * Real.sqrt t := by
    linarith only [low, h, mul_le_mul_of_nonneg_right rank ht0]
  have hv := pow_le_pow_left₀ (mul_nonneg hD.le ht0) h' 2
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ d),
    Real.sq_sqrt hs0, Real.sq_sqrt ht0] at hv
  rcases ht0.eq_or_lt with hz|ht1
  · change D^2 * t ≤ 100 * d * s
    rw [← hz, mul_zero]; positivity
  · apply le_of_mul_le_mul_right _ ht1
    change D^2 * t * t ≤ 100 * d * s * t
    linarith

lemma margin {ℓ n : ℝ} (hl : 10^36 ≤ ℓ) (hn : 0 ≤ n) :
    100 * (exp ℓ)^2 * (2 * n / ℓ^10) ≤ (Size45.D ℓ:ℝ)^2 * n := by
  have h1 : 1 ≤ ℓ := by linarith
  have h0 : 0 < ℓ := by linarith
  have hD : exp ℓ / (4 * ℓ^3) ≤ (Size45.D ℓ:ℝ) := by
    have h := Nat.lt_floor_add_one (exp ℓ / (2 * ℓ^3))
    change exp ℓ / (2 * ℓ^3) < (Size45.D ℓ:ℝ) + 1 at h
    have e : exp ℓ / (2 * ℓ^3) = 2 * (exp ℓ / (4 * ℓ^3)) := by ring
    have b : (16:ℝ) ≤ Size45.D ℓ := by exact_mod_cast Size45.lower hl
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD 2) hn)
  have h4 : 3200 ≤ ℓ^4 := by linarith [le_self_pow₀ h1 (by decide : (4:ℕ) ≠ 0)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h4 hn]

theorem small (S : V → Prop) (ℓ : ℝ) (hl : 10^36 ≤ ℓ)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V) (hb : bilinear G (exp ℓ))
    (hs : ((univ.filter S).card : ℝ) ≤ 2 * (Fintype.card V:ℝ) / ℓ^10) :
    exp ℓ * ((univ.filter (inT G.nb S (Size45.D ℓ) 4)).card : ℝ) ≤
      5 * Fintype.card V := by
  let d := exp ℓ
  let D := Size45.D ℓ
  let n := (Fintype.card V : ℝ)
  let s := ((univ.filter S).card : ℝ)
  let T := lev G.nb S (2*D)
  obtain ⟨hd,hD,_,_⟩ := Resolve45.constants hl
  obtain ⟨big,_,rank⟩ := Margin45.margins hl hn
  have hD2 : 0 < (D:ℝ)^2 := pow_pos hD _
  have rs : d * s ≤ D*n := by
    have h : 500 * d * s ≤ D*n :=
      (mul_le_mul_of_nonneg_left (hs.trans (le_add_of_nonneg_right (by positivity)))
       (show 0 ≤ 500*d by positivity)).trans rank
    linarith [show 0 ≤ d*s by positivity]
  have rs2 : 100 * d^2 * s ≤ (D:ℝ)^2 * n :=
    (mul_le_mul_of_nonneg_left hs (by positivity)).trans (margin hl (by positivity))
  have step i (hi : ((univ.filter (T i)).card : ℝ) ≤ s) :
      (D:ℝ)^2 * ((univ.filter (T (i+1))).card : ℝ) ≤ 100 * d * s := by
    refine (next (T i) (T (i+1)) d D hd hD hb
      ((mul_le_mul_of_nonneg_left hi (by positivity)).trans rs) ?_).trans
      (mul_le_mul_of_nonneg_left hi (by positivity))
    intro v hv
    have hv' : 2*D < ((G.nb v).filter (T i)).card := hv
    exact_mod_cast hv'.le
  have mono : ∀ i, ((univ.filter (T i)).card : ℝ) ≤ s := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      apply le_of_mul_le_mul_left _ hD2
      refine (step i ih).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      change 100*exp ℓ ≤ (Size45.D ℓ:ℝ)^2
      linarith
  have per i : d * ((univ.filter (T (i+1))).card : ℝ) ≤ n := by
    apply le_of_mul_le_mul_left _ hD2
    linarith only [mul_le_mul_of_nonneg_left (step i (mono i)) (show 0 ≤ d by positivity), rs2]
  let A (i : ℕ) := univ.filter (T (i+1))
  have sub : univ.filter (inT G.nb S D 4) ⊆ (range 5).biUnion A := by
    intro v hv
    obtain ⟨i, hi1, hi2, hi⟩ := (mem_filter.1 hv).2
    refine mem_biUnion.2 ⟨i - 1, mem_range.2 (by omega), mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rwa [Nat.sub_add_cancel hi1]
  have hsize : ((univ.filter (inT G.nb S D 4)).card : ℝ) ≤ ∑ i ∈ range 5, ((A i).card:ℝ) :=
    by exact_mod_cast (card_le_card sub).trans card_biUnion_le
  refine le_trans (mul_le_mul_of_nonneg_left hsize (exp_pos ℓ).le) ?_
  rw [mul_sum]
  exact (sum_le_sum (s := range 5) fun i _ => per i).trans_eq (by simp [n])

end Scale48
#print axioms Scale48.small
