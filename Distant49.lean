module
public import Corners49

@[expose] public section

/-! Sum the actual discrepancy terms over all centres, tests and
directed moves. The incidence matrix for the six-step ball is paid
for once. The estimates are unnormalised counts. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Locality45 Moves49 Cutoff45
open Spectral45 Rates49 Redraw48 Corners49
namespace Distant49
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K κ : ℝ} {x y z : V} {i : ↥(L x)}
    (H : Frame G L ℓ K) (J : Frame G (mark G L x i) ℓ K)

def near (H : Frame G L ℓ K) (x : V) (F : LState G L → ℝ) :=
  2 * ∑ z ∈ Near48.ball G 32 x, ∑ a, Centre48.coef H x z a *
    (Near48.W G ℓ 32 x z * (exp (-Terminal48.b ℓ) / Terminal48.b ℓ * normSq F +
      Graph48.rate (Fintype.card C) ℓ * Graph48.localSum L ℓ F (Graph48.block G x z a)))

def far (H : Frame G L ℓ K) (x : V) (F : LState G L → ℝ) :=
  2 * ∑ z ∈ univ \ Near48.ball G 32 x, ∑ a, Centre48.coef H x z a *
    change (Rec45.centreDraw G L ℓ x z a)
      (tag (Centre48.J G L ℓ x) (Centre48.ev H x z a) (Centre48.m H x z)) F

lemma parts (x : V) (F : LState G L → ℝ) :
    Graph48.centres H x F (Near48.ball G 32 x) (Near48.W G ℓ 32 x) =
      near H x F + far H x F := by
  rw [Graph48.centres, near, far, ← mul_add, ← sum_sdiff (subset_univ (Near48.ball G 32 x)), add_comm (∑ _ ∈ univ \ Near48.ball G 32 x, _)]
  refine congrArg (2 * ·) (congrArg₂ (· + ·) (sum_congr rfl fun z hz =>
    sum_congr rfl fun _ _ => ?_) (sum_congr rfl fun z hz => sum_congr rfl fun _ _ => ?_))
  · rw [ite_eq_left hz]
  · rw [ite_eq_right (mem_sdiff.mp hz).2]

def charge (H : Frame G L ℓ K) (u : ℝ) (f : LState G L → ℝ) (x : V) (i : ↥(L x)) :=
  ∑ z, ∑ y ∈ Near48.ball G 6 z, ∑ s : Env G L x i, both H z y u f s

def price (ℓ κ : ℝ) := 2 * Centre48.limit ℓ * (2 * (100 * κ))
def penalty (ℓ κ : ℝ) := price ℓ κ * (2 * Operator49.budget ℓ)

lemma price_nn (ℓ : ℝ) (hκ : 1 ≤ κ) : 0 ≤ price ℓ κ := by
  have : 0 ≤ κ := by linarith
  unfold price Centre48.limit
  positivity

lemma collapse (u : ℝ) (f : LState G L → ℝ) (x : V) :
    (∑ i : ↥(L x), charge H u f x i) =
      2 * ∑ s, grad u f x s * ∑ z, Restore49.weight H s x z *
        ∑ y ∈ Near48.ball G 6 z, grad u f y s := by
  rw [show (∑ i : ↥(L x), charge H u f x i) =
      ∑ i : ↥(L x), ∑ z, ∑ y ∈ Near48.ball G 6 z, ∑ s : Env G L x i, both H z y u f s
      from rfl, sum_comm]
  have e (z y : V) :
      (∑ i : ↥(L x), ∑ s : Env G L x i, both H z y u f s) =
      2 * ∑ s, grad u f x s * (Restore49.weight H s x z * grad u f y s) :=
    endpoints u f (fun s => Restore49.weight H s x z * grad u f y s) x
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm, sum_comm (s:=univ) (t:=Near48.ball G 6 z)]
  refine sum_congr rfl fun y _ => ?_
  rw [e, mul_sum]

theorem all_charges (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
    (u : ℝ) (f : LState G L → ℝ) :
    (∑ x, ∑ i : ↥(L x), charge H u f x i) ≤
      2 * Operator49.budget ℓ * energy u f := by
  simp_rw [collapse H]
  rw [← mul_sum, sum_comm, mul_assoc, energy, mul_sum (a:=Operator49.budget ℓ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) (by norm_num)
  exact (Operator49.quadratic H hn hb he s (fun x => grad u f x s)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => grad_sq u f s x) (Operator49.bnn ℓ))

variable (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include hn hb he

theorem fixed (hκ : 1 ≤ κ) (f : LState G L → ℝ) :
    far J x (field (x:=x) (i:=i) (κ*ℓ) f) ≤ price ℓ κ * charge H (κ*ℓ) f x i := by
  let B z := ∑ y ∈ Near48.ball G 6 z, ∑ s : Env G L x i, both H z y (κ*ℓ) f s
  have hB z : 0 ≤ B z := sum_nonneg fun _ _ => sum_nonneg fun _ _ => both_nn _ _ _ _ _ _
  let A := univ \ Near48.ball G 32 x
  have hk : 0 ≤ κ := by linarith
  have sub : ∑ z ∈ A, B z ≤ charge H (κ*ℓ) f x i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hB z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sub (price_nn ℓ hκ))
  rw [far, price, mul_assoc 2 (Centre48.limit ℓ), mul_assoc 2 (Centre48.limit ℓ * _), mul_sum (s:=A) (a:=Centre48.limit ℓ * _)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z hz => ?_) (by norm_num : (0:ℝ) ≤ 2)
  have hfar : ¬ reach G 32 x z := fun h => (mem_sdiff.mp hz).2
    (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Centre48.coef_sum J x z)
    (mul_nonneg (by positivity) (hB z)))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rcases (Centre48.nn_coef J x z a).eq_or_lt with h0|ha
  · rw [← h0, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (test H J hn hb he hfar a ha hκ f) ha.le

/-- This is the entire second summand of 'parts', summed over moves.
The frame for a marked graph is constructed by 'Moves49.frame'. -/
theorem aggregate (hκ : 1 ≤ κ) (f : LState G L → ℝ)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2) :
    (∑ x, ∑ i : ↥(L x), far (frame H hban x i) x (field (x:=x) (i:=i) (κ*ℓ) f)) ≤
      penalty ℓ κ * energy (κ*ℓ) f := by
  rw [penalty, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (all_charges H hn hb he (κ*ℓ) f) (price_nn ℓ hκ))
  simp only [mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun i _ => fixed H (frame H hban x i) hn hb he hκ f

end Distant49
#print axioms Distant49.parts
#print axioms Distant49.all_charges
#print axioms Distant49.aggregate
