module
public import Series48

@[expose] public section

/-! Construct the deterministic local envelope, with an explicit row
bound valid at every radius. The parameter choices 12 and 32 are allowed. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Spectral45 Stationary45
open Boundary44 Locality45 Redraw48
namespace Near48
set_option maxHeartbeats 1500000

variable {V : Type*} [Fintype V]

def D (G : Network V) (ℓ : ℝ) (x y : V) :=
  8 / (Size45.D ℓ:ℝ) * (if y ∈ G.nb x then 1 else 0)

def W (G : Network V) (ℓ : ℝ) (r : ℕ) (x z : V) :=
  Series48.front (D G ℓ) (2*r+2) x z + 2 * Rate48.rho ℓ ^ (2*r+2)

def ball (G : Network V) (r : ℕ) (x : V) := univ.filter (reach G r x)

omit [Fintype V] in
lemma entry_nn (G : Network V) (ℓ : ℝ) (x y : V) : 0 ≤ D G ℓ x y := by
  unfold D
  split_ifs <;> positivity

lemma entry_row (G : Network V) (ℓ : ℝ) (deg : ∀ x, ((G.nb x).card : ℝ) ≤ exp ℓ) (x : V) :
    ∑ y, D G ℓ x y ≤ (8 / (Size45.D ℓ:ℝ)) * exp ℓ := by
  simp only [D, ← mul_sum, sum_boole]
  have h : univ.filter (fun y => y ∈ G.nb x) = G.nb x := by ext; simp
  rw [h]
  exact mul_le_mul_of_nonneg_left (deg x) (by positivity)

lemma nn (G : Network V) (ℓ : ℝ) (r : ℕ) (x z : V) : 0 ≤ W G ℓ r x z :=
  add_nonneg (Series48.front_nn (entry_nn G ℓ) _ _ _)
    (mul_nonneg (by norm_num) (pow_nonneg (Rate48.nn ℓ) _))

theorem row (G : Network V) (ℓ : ℝ) (deg : ∀ x, ((G.nb x).card : ℝ) ≤ exp ℓ)
    (r : ℕ) (x : V) :
    ∑ z ∈ ball G r x, W G ℓ r x z ≤
      (∑ i ∈ range (2*r+2), (8 / (Size45.D ℓ:ℝ) * exp ℓ)^i) +
        (1 + exp ℓ)^r * (2 * Rate48.rho ℓ ^ (2*r+2)) := by
  rw [show (∑ z ∈ ball G r x, W G ℓ r x z) =
    ∑ z ∈ ball G r x, (Series48.front (D G ℓ) (2*r+2) x z +
      2 * Rate48.rho ℓ ^ (2*r+2)) from rfl, sum_add_distrib, sum_const, nsmul_eq_mul]
  exact add_le_add ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
    Series48.front_nn (entry_nn G ℓ) (2*r+2) x z).trans
    (Series48.row (entry_nn G ℓ) (by positivity) (entry_row G ℓ deg) (2*r+2) x))
    (mul_le_mul_of_nonneg_right (Volume45.ball_card (exp ℓ) deg x r)
      (mul_nonneg (by norm_num) (pow_nonneg (Rate48.nn ℓ) _)))

variable {C : Type*} [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K : ℝ} (H : Frame G L ℓ K) (x : V)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V) (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))

omit [Fintype C] in
lemma compare (hl : 10^36 ≤ ℓ) (s : LState G L) (u v : V) :
    Resolve45.kernel G L ℓ s u v ≤ D G ℓ u v := by
  have hβ : 0 ≤ (exp ℓ ^ 3)⁻¹ := by positivity
  have h1 := (Resolve45.constants hl).2.2.2.1
  let T := fun z => Centre45.region G L ℓ z s
  have ht : tw T ((exp ℓ ^ 3)⁻¹) u * tw T ((exp ℓ ^ 3)⁻¹) v ≤ 1 :=
    (mul_le_of_le_one_left (tw_nonneg T hβ v) (tw_le_one T h1 u)).trans (tw_le_one T h1 v)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ht)
    (ite_nonneg' (v ∈ G.nb u))

include hn hb he

theorem envelope (r : ℕ) (z : V) (s : LState G L) (hs : Centre48.J G L ℓ x s) :
    Centre48.m H x z s ≤ W G ℓ r x z := by
  have hM : ∀ u v, 0 ≤ Resolve45.kernel G L ℓ s u v :=
    Lw_nonneg G.nb _ (Nat.cast_nonneg _) (by positivity)
  exact Series48.bound hM (compare H.min s) (Centre48.res H hn hb he s hs.1)
    (Rate48.nn ℓ) (Rate48.half H.min hn) (Rate48.contract H hn hb s hs.1) _ x z

/-- The previous weighted graph reduction, now with a specific choice of
the deterministic ball and weights, requiring no envelope hypothesis. -/
theorem weighted (F : LState G L → ℝ) (r : ℕ) :
    part F (fun s => Frame45.short L ℓ s x) ≤
      part F (many G L ℓ) + (1/32) * normSq F +
      2 * Graph48.localSum L ℓ F (Shape45.S G x x x) + Graph48.walk H x F +
      Graph48.centres H x F (ball G r x) (W G ℓ r x) :=
  Graph48.weighted H x hn hb he F _ _ (fun z _ => nn G ℓ r x z)
    (fun z _ => envelope H x hn hb he r z)

end Near48
#print axioms Near48.row
#print axioms Near48.envelope
#print axioms Near48.weighted
