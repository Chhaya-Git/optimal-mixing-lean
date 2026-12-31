module
public import PayBP50

@[expose] public section

/-! The sparse induced-set event already handles the smallest support sizes. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 PaperB TiltBO50 ScalarBO50 TailBO50 EnsembleY50 RangeF50
namespace SmallBP50
set_option maxHeartbeats 1900000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p : I → ℝ} {f g : V → ℝ} {X T : Finset V}
    {n d m k h s q : ℕ} {ℓ r x y u B z : ℝ}

lemma price (G : Network V) (hr : 0 ≤ r)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ B)
    (ht : ∀ x ∉ T, f x=0 ∧ g x=0) :
    form G r f g ≤ (G.incid T + (T.card:ℝ)*T.card*r)*B := by
  have he (x y : V) :
      matrix G r x y*f x*g y ≤ ((if y ∈ G.nb x then 1 else 0)+r)*B := by
    have hm : |matrix G r x y| ≤ (if y ∈ G.nb x then 1 else 0)+r := by
      rw [matrix]
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg hr,abs_of_nonneg (by split <;> simp)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (hf x)).trans hm) (hg y)
      (abs_nonneg _) ((abs_nonneg _).trans hm)
  have hh : form G r f g = ∑ x ∈ T, ∑ y ∈ T, matrix G r x y*f x*g y := by
    rw [form]
    symm
    refine Eq.trans (sum_congr rfl (fun x _ =>
      sum_subset (subset_univ T) (f:=fun y => matrix G r x y*f x*g y)
        (fun y _ hy => by rw [(ht y hy).2,mul_zero]))) ?_
    exact sum_subset (subset_univ T) (fun x _ hx => by simp [(ht x hx).1])
  rw [hh]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => he x y).trans_eq ?_
  have hk (x : V) : (T.filter (· ∈ G.nb x)) = G.nb x ∩ T := by ext;simp [and_comm]
  simp only [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole,hk,Network.incid,
    Nat.cast_sum]

lemma tiny (H : Range (Fintype.card V) d q ℓ) (hb : 0 ≤ B)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ B)
    (ht : ∀ x ∉ T, f x=0 ∧ g x=0)
    (hw : SparseM50.small 4 (1/(d:ℝ)^3) G)
    (hs : (T.card:ℝ) ≤ PayBP50.floor (Fintype.card V) d) :
    ¬excess f g ℓ (d/(Fintype.card V:ℝ)) B T.card G := by
  have hd := H.data.hd
  have hn := H.data.hn
  have he : (G.incid T:ℝ) ≤ 4*(T.card:ℝ) := by
    rcases T.eq_empty_or_nonempty with he|he
    · simp [he,Network.incid]
    exact_mod_cast (hw T (by rw [← mul_div_assoc,mul_one];exact hs) he).le
  have hp : (T.card:ℝ)*(d/(Fintype.card V:ℝ)) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (d/(Fintype.card V:ℝ)))).trans
    unfold PayBP50.floor
    field_simp
    nlinarith [H.data.high,H.data.hl]
  unfold excess cost
  apply not_lt.mpr
  refine (price G (by positivity) hf hg ht).trans ?_
  refine le_add_of_le_of_nonneg ?_ (by unfold mass energy; positivity)
  linarith only [mul_le_mul_of_nonneg_right he hb,
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (T.card:ℝ)*B),
    mul_le_mul_of_nonneg_left H.data.hl (by positivity : 0 ≤ (T.card:ℝ)*B),
    show 0 ≤ (T.card:ℝ)*B by positivity]

end SmallBP50
#print axioms SmallBP50.tiny
