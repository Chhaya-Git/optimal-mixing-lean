module
public import Sweep48
public import Local48

@[expose] public section

/-! The five-level reduction in terms of actual single-site variances.
All weights in the local sums are independent of the colouring. Only
the difference-of-squares term for the remaining centres uses an
endpoint-dependent weight. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Rec45 Shape45 Cutoff45
open Spectral45 Stationary45 Redraw48
namespace Graph48
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
  {ℓ K : ℝ} (H : Frame G L ℓ K) (x : V)

def localSum (L : V → Finset C) (ℓ : ℝ) (F : LState G L → ℝ) (A : Finset V) :=
  ∑ y ∈ A, condVar (experiment L {y} (lim ℓ)) F

def rate (q : ℕ) (ℓ : ℝ) := (log q + 4) / Terminal48.b ℓ

def walk (F : LState G L → ℝ) :=
  rate (Fintype.card C) ℓ * ∑ i, Terminal48.coeff H x i *
    localSum L ℓ F (U G i.2.1 i.2.2 x)

def block (G : Network V) (x z : V) : Centre48.Index V → Finset V
  | none => U G z z x
  | some (_,u) => U G u.1 u.2 x

def centres (F : LState G L → ℝ) (N : Finset V) (W : V → ℝ) :=
  2 * ∑ z, ∑ a, Centre48.coef H x z a *
    (if z ∈ N then W z * (exp (-Terminal48.b ℓ) / Terminal48.b ℓ * normSq F +
        rate (Fintype.card C) ℓ * localSum L ℓ F (block G x z a))
     else change (centreDraw G L ℓ x z a)
        (tag (Centre48.J G L ℓ x) (Centre48.ev H x z a) (Centre48.m H x z)) F)

lemma divide (F : LState G L → ℝ) (A : Finset V) (hA : Indep G A) (hl : 0 < ℓ) :
    condEnt (experiment L A (lim ℓ)) F / Terminal48.b ℓ ≤
      rate (Fintype.card C) ℓ * localSum L ℓ F A := by
  rw [rate, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (Local48.independent L (lim ℓ) F A hA)
    (Terminal48.b_pos hl).le

lemma walk_le (F : LState G L → ℝ) :
    Terminal48.walkError H x F ≤ walk H x F := by
  rw [walk, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (divide F _ (U_indep G i.2.1 i.2.2 x) H.pos)
    (Terminal48.coeff_nonneg H x i)

lemma block_le (F : LState G L → ℝ) (z : V) (a : Centre48.Index V)
    (hl : 0 < ℓ) :
    condEnt (centreDraw G L ℓ x z a) F / Terminal48.b ℓ ≤
      rate (Fintype.card C) ℓ * localSum L ℓ F (block G x z a) := by
  rcases a with _|⟨_,u,p⟩
  · exact divide F _ (U_indep G z z x) hl
  · exact divide F _ (U_indep G u p x) hl

lemma centres_le (F : LState G L → ℝ) (N : Finset V) (W : V → ℝ)
    (hW : ∀ z ∈ N, 0 ≤ W z) :
    Centre48.error H x F N W ≤ centres H x F N W := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left ?_ (Centre48.nn_coef H x z a)) (by norm_num)
  by_cases h : z ∈ N
  · simp only [h, ite_true]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (block_le x F z a H.pos)) (hW z h)
  · simp only [h, ite_false, le_refl]

/-- Deterministic graph theorem. F and the selection of centres may be
chosen after fixing the graph and the lists. The empirical contribution
and the endpoint discrepancy remain on the right. -/
theorem weighted (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
    (F : LState G L → ℝ) (N : Finset V) (W : V → ℝ)
    (hW : ∀ z ∈ N, 0 ≤ W z)
    (henv : ∀ z ∈ N, ∀ s, Centre48.J G L ℓ x s → Centre48.m H x z s ≤ W z) :
    part F (fun s => Frame45.short L ℓ s x) ≤
      part F (many G L ℓ) + (1/32) * normSq F +
      2 * localSum L ℓ F (S G x x x) + walk H x F + centres H x F N W := by
  exact (Sweep48.weighted H x hn hb he F N W hW henv).trans
    (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Product48.both L (lim ℓ) F _ (S_indep G x x x)).2 (by norm_num))) (walk_le H x F))
      (centres_le H x F N W hW))

end Graph48
#print axioms Graph48.weighted
