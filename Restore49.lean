module
public import Witness48

@[expose] public section

/-! The restored colouring may have more short lists than the endpoint
of a successful test. Retain the same contraction rate after allowing
the full increase in the count, then truncate the weight elsewhere. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Spectral45 Stationary45
open Resolve45 Boundary44 Locality45 Redraw48 Rare44
namespace Restore49
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L L' : V → Finset C}
    {ℓ K : ℝ} {x z : V}

def good (ℓ : ℝ) (s : LState G L) : Prop :=
  ((univ.filter (Frame45.short L ℓ s)).card : ℝ) ≤
    2 * (Fintype.card V : ℝ) / ℓ^10 + (1 + exp ℓ)^3

def weight (H : Frame G L ℓ K) (s : LState G L) (x z : V) : ℝ :=
  if good ℓ s then Witness48.weight H s x z else 0

lemma nn (H : Frame G L ℓ K) (s : LState G L) (x z : V) : 0 ≤ weight H s x z :=
  by unfold weight; split_ifs; exact Witness48.weight_nn H s x z; exact le_rfl

omit [Fintype C] in
lemma small (S : V → Prop) (hl : 10^36 ≤ ℓ)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V) (hb : bilinear G (exp ℓ))
    (hs : ((univ.filter S).card : ℝ) ≤
      2 * (Fintype.card V:ℝ) / ℓ^10 + (1 + exp ℓ)^3) :
    exp ℓ * ((univ.filter (inT G.nb S (Size45.D ℓ) 4)).card : ℝ) ≤
      500 * Fintype.card V := by
  let d := exp ℓ
  let D := Size45.D ℓ
  let n := (Fintype.card V : ℝ)
  let s := ((univ.filter S).card : ℝ)
  let T := lev G.nb S (2*D)
  obtain ⟨hd,hD,_,_⟩ := Resolve45.constants hl
  obtain ⟨big,b,rank⟩ := Margin45.margins hl hn
  have hD2 : 0 < (D:ℝ)^2 := pow_pos hD _
  have rs : d * s ≤ D*n := by
    have h : 500 * d * s ≤ D*n :=
      (mul_le_mul_of_nonneg_left hs (by positivity)).trans rank
    linarith [show 0 ≤ d*s by positivity]
  have rs2 : d^2 * s ≤ (D:ℝ)^2 * n :=
    (mul_le_mul_of_nonneg_left hs (by positivity)).trans b
  have step i (hi : ((univ.filter (T i)).card : ℝ) ≤ s) :
      (D:ℝ)^2 * ((univ.filter (T (i+1))).card : ℝ) ≤ 100 * d * s := by
    refine (Scale48.next (T i) (T (i+1)) d D hd hD hb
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
  have per i : d * ((univ.filter (T (i+1))).card : ℝ) ≤ 100*n := by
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
  exact (sum_le_sum (s := range 5) fun i _ => per i).trans_eq (by simp [n]; ring)

variable (H : Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
  (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include H hn hb

theorem contract (s : LState G L) (hs : good ℓ s) :
    Series48.contraction (kernel G L ℓ s) (Rate48.rho ℓ) := by
  intro f
  let d := exp ℓ
  let T := fun x => Centre45.region G L ℓ x s
  let k := 1000 * Real.sqrt d
  let D := (Size45.D ℓ:ℝ)
  obtain ⟨hd,hD,_⟩ := Resolve45.constants H.min
  have hk : 0 < k := by positivity
  have hbnd : 10^6 * d ≤ k^2 := by
    rw [show k = 1000 * Real.sqrt d by rfl, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hs' : 100 * d * ((univ.filter T).card : ℝ) ≤ k * Fintype.card V := by
    have hsmall : d * ((univ.filter T).card : ℝ) ≤ 500 * Fintype.card V :=
      small _ H.min hn hb hs
    have hd1 : 50 ≤ Real.sqrt d := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      unfold d
      linarith [H.min, Real.add_one_le_exp ℓ]
    have hk1 : 50000 ≤ k := by unfold k; linarith
    linarith only [hsmall, mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg (Fintype.card V))]
  let M := Lw G.nb T k ((d^3)⁻¹)
  have hscl (x y : V) : kernel G L ℓ s x y = (k/D) * M x y := by
    change 8 / D * _ * _ = k/D * (8/k * _ * _)
    field_simp
    unfold T d
    ring
  have hraw : 4 * ∑ x, (∑ y, M x y * f y)^2 ≤ ∑ x, (f x)^2 :=
    Spectral45.contract G T d k hd hk hbnd hs' hb f
  have eq : (k/D)^2 = Rate48.rho ℓ ^ 2 * 4 := by unfold k D d Rate48.rho; ring
  simp_rw [hscl, mul_assoc, ← mul_sum, mul_pow, ← mul_sum, eq]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hraw (sq_nonneg _)

include he in
theorem multiplier (H' : Frame G L' ℓ K) (far : ¬ reach G 32 x z)
    (a : Centre48.Index V) (hc : 0 < Centre48.coef H x z a)
    (s : LState G L) (t : LState G L')
    (hl : ∀ y, ¬ reach G 1 x y → L y = L' y)
    (hv : ∀ y, y ≠ x → y ∉ Graph48.block G x z a → s.1.val y = t.1.val y) :
    tag (Centre48.J G L ℓ x) (Centre48.ev H x z a) (Centre48.m H x z) s ≤
      weight H' t x z := by
  by_cases hs : Centre48.J G L ℓ x s
  · have ht : good ℓ t := (Volume48.short_count H a s t hl hv).trans
      (add_le_add_left (le_of_not_gt hs.1) _)
    rw [weight, ite_eq_left ht]
    exact Witness48.multiplier H H' hn hb he far a hc s t hl hv
  · rw [tag, ind_neg hs, zero_mul, zero_mul]
    exact nn H' t x z

end Restore49
#print axioms Restore49.contract
#print axioms Restore49.multiplier
