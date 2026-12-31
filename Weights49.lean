module
public import Distant49

@[expose] public section

/-! Deterministic weights for the local derivative terms. The formula
uses the free graph and the palette size. Neither the current lists nor
the prescribed colours enter it. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Shape45 Geometry45
open Spectral45 Rates49 Redraw48
namespace Weights49
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K : ℝ} {x y z : V}

abbrev Walk (V : Type*) := Fin 4 × V × V

def tc (G : Network V) (ℓ : ℝ) (x : V) (i : Walk V) :=
  (2 * (Size45.D ℓ:ℝ))⁻¹ ^ i.1.val * Levels44.walks (Cdir G x) i.1.val (x,x) i.2

def cc (G : Network V) (ℓ : ℝ) (x z : V) : Centre48.Index V → ℝ
  | none => 1
  | some (k,w) => 2 / (Size45.D ℓ:ℝ) * (2 * (Size45.D ℓ:ℝ))⁻¹ ^ k.val *
      Levels44.walks (Cdir G x) (k.val+1) (z,z) w

def linear (G : Network V) (q : ℕ) (ℓ : ℝ) (x : V) (g : V → ℝ) :=
  Graph48.rate q ℓ *
    (∑ i, tc G ℓ x i * ∑ y ∈ U G i.2.1 i.2.2 x, g y) +
  2 * ∑ z ∈ Near48.ball G 32 x, ∑ a, cc G ℓ x z a *
    (Near48.W G ℓ 32 x z * (Graph48.rate q ℓ * ∑ y ∈ Graph48.block G x z a, g y))

def frac (G : Network V) (q : ℕ) (ℓ : ℝ) (x y : V) :=
  linear G q ℓ x (fun v => if v = y then 1 else 0)

def walkSum (ℓ : ℝ) := ∑ k ∈ range 4, (exp ℓ / (2 * (Size45.D ℓ:ℝ))) ^ k

def cap (q : ℕ) (ℓ : ℝ) :=
  Graph48.rate q ℓ * walkSum ℓ +
    2 * (Operator49.wrow ℓ 32 * (Centre48.limit ℓ * Graph48.rate q ℓ))

def noise (ℓ : ℝ) :=
  2 * (Operator49.wrow ℓ 32 * (Centre48.limit ℓ * (exp (-Terminal48.b ℓ) / Terminal48.b ℓ)))

lemma expand (G : Network V) (q : ℕ) (ℓ : ℝ) (x : V) (g : V → ℝ) :
    linear G q ℓ x g = ∑ y, frac G q ℓ x y * g y := by
  have eq (A : Finset V) (y : V) :
      (∑ v ∈ A, if v = y then (1:ℝ) else 0) * g y = if y ∈ A then g y else 0 := by
    simp only [sum_ite_eq', ite_mul, one_mul, zero_mul]
  simp only [frac, linear, add_mul, sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · conv_rhs => simp only [mul_assoc, sum_mul, eq]
    conv_rhs => rw [← mul_sum, sum_comm]
    simp only [← mul_sum, Fintype.sum_ite_mem]
  · conv_rhs => simp only [mul_assoc, sum_mul, eq]
    conv_rhs => rw [← mul_sum, sum_comm]
    refine congrArg (2 * ·) (sum_congr rfl fun z _ => ?_)
    conv_rhs => rw [sum_comm]
    simp only [← mul_sum, Fintype.sum_ite_mem]

variable (H : Frame G L ℓ K)
include H

lemma term (x : V) (i : Walk V) : tc G ℓ x i = Terminal48.coeff H x i := rfl
lemma centre (x z : V) (a : Centre48.Index V) : cc G ℓ x z a = Centre48.coef H x z a := by
  rcases a with _|⟨_,_⟩ <;> rfl

lemma rate_nn : 0 ≤ Graph48.rate (Fintype.card C) ℓ := by
  have h : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast H.hq
  exact div_nonneg (add_nonneg (Real.log_nonneg h) (by norm_num)) (Terminal48.b_pos H.pos).le

lemma nn (x y : V) : 0 ≤ frac G (Fintype.card C) ℓ x y := by
  simp only [frac, linear, term H, centre H]
  have p (v : V) : 0 ≤ (if v = y then (1:ℝ) else 0) := by split <;> norm_num
  exact add_nonneg (mul_nonneg (rate_nn H) (sum_nonneg fun i _ =>
    mul_nonneg (Terminal48.coeff_nonneg H x i) (sum_nonneg fun _ _ => p _)))
    (mul_nonneg (by norm_num) (sum_nonneg fun z _ => sum_nonneg fun a _ =>
      mul_nonneg (Centre48.nn_coef H x z a) (mul_nonneg (Near48.nn _ _ _ _ _)
        (mul_nonneg (rate_nn H) (sum_nonneg fun _ _ => p _)))))

lemma near_bound (x : V) {c : ℝ} (hc : 0 ≤ c) :
    (2 * ∑ z ∈ Near48.ball G 32 x, ∑ a, Centre48.coef H x z a *
      (Near48.W G ℓ 32 x z * c)) ≤
      2 * (Operator49.wrow ℓ 32 * (Centre48.limit ℓ * c)) := by
  have hlim : 0 ≤ Centre48.limit ℓ := by unfold Centre48.limit; positivity
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right
    (Near48.row G ℓ H.deg 32 x) (mul_nonneg hlim hc))) (by norm_num)
  rw [sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_mul, mul_left_comm (Near48.W _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (Centre48.coef_sum H x z)
    (mul_nonneg (Near48.nn _ _ _ _ _) hc)

lemma upper (x : V) (g : V → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ u p, ∑ y ∈ U G u p x, g y ≤ c) :
    linear G (Fintype.card C) ℓ x g ≤ cap (Fintype.card C) ℓ * c := by
  have hb z a : ∑ y ∈ Graph48.block G x z a, g y ≤ c := by
    rcases a with _|⟨_,g,p⟩
    · exact hu z z
    · exact hu g p
  simp only [linear, term H, centre H, cap, add_mul, mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (rate_nn H))
    (le_trans ?_ (near_bound H x (mul_nonneg (rate_nn H) hc)))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (Terminal48.coeff_sum H x) hc)
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu _ _)
      (Terminal48.coeff_nonneg H x i)
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hb z a) (rate_nn H)) (Near48.nn _ _ _ _ _))
          (Centre48.nn_coef H x z a)) (by norm_num)

theorem entry (x y : V) : frac G (Fintype.card C) ℓ x y ≤ cap (Fintype.card C) ℓ := by
  refine (upper H x (fun v => if v = y then 1 else 0) zero_le_one ?_).trans_eq (mul_one _)
  intro u p
  rw [sum_ite_eq']
  split <;> norm_num

theorem row (x : V) : ∑ y, frac G (Fintype.card C) ℓ x y ≤
    cap (Fintype.card C) ℓ * (exp ℓ)^2 := by
  have h := upper H x (fun _ => 1) (sq_nonneg (exp ℓ))
    (by intro u p; simpa using Volume48.U_size H u p x)
  rw [expand] at h
  simpa only [mul_one] using h

theorem combine (x : V) (F : LState G L → ℝ) :
    Graph48.walk H x F + Distant49.near H x F ≤ noise ℓ * normSq F +
      ∑ y, frac G (Fintype.card C) ℓ x y *
        condVar (experiment L {y} (Cutoff45.lim ℓ)) F := by
  have h := near_bound H x (mul_nonneg
    (div_nonneg (exp_pos (-Terminal48.b ℓ)).le (Terminal48.b_pos H.pos).le) (normSq_nn F))
  rw [← expand]
  simp only [Graph48.walk, Distant49.near, Graph48.localSum, linear, term H, centre H, noise,
    mul_add, sum_add_distrib, mul_assoc]
  rw [← add_assoc, add_comm (_ * _) (_ * _), add_assoc]
  exact add_le_add h le_rfl

end Weights49
#print axioms Weights49.entry
#print axioms Weights49.row
#print axioms Weights49.combine
