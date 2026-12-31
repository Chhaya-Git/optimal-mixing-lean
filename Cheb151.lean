module
public import Main149

@[expose] public section

/-! Two initial states can be separated by a common event when the
difference of means dominates the standard deviations at both starts. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1600000

private theorem mean_affine151 {I : Type} (S : Finset I)
    (hn : 0 < (S.card:ℝ)) (g f h : I → ℝ) (u v w : ℝ)
    (hp : ∀ i ∈ S, u + v * g i + w * f i ≤ h i) :
    u + v * ((∑ i ∈ S, g i) / S.card) + w * ((∑ i ∈ S, f i) / S.card) ≤
      (∑ i ∈ S, h i) / S.card := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (sum_le_sum hp) hn.le)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum,←mul_sum,
    add_div,add_div,mul_div_cancel_left₀ _ hn.ne',mul_div_assoc,mul_div_assoc]

variable {V C : Type} [Fintype V] [Fintype C] {G : Network V}

private theorem affine_iter151 (hn : 0 < Fintype.card V)
    (g f h : G.State C → ℝ) (u v w : ℝ)
    (hp : ∀ z, u + v * g z + w * f z ≤ h z) (k : ℕ) (s : G.State C) :
    u + v * G.heat^[k] g s + w * G.heat^[k] f s ≤ G.heat^[k] h s := by
  induction k generalizing s with
  | zero => exact hp s
  | succ k ih =>
    have hu : 0 < ((univ : Finset V).card:ℝ) := by rw [card_univ]; exact Nat.cast_pos.mpr hn
    simp only [Function.iterate_succ_apply',Network.heat]
    rw [←card_univ]
    refine mean_affine151 univ hu (fun x => G.draw x (G.heat^[k] g) s)
      (fun x => G.draw x (G.heat^[k] f) s) (fun x => G.draw x (G.heat^[k] h) s) u v w ?_
    intro x _
    exact mean_affine151 (G.legal x s) (G.size_pos x s)
      (fun i => G.heat^[k] g (G.paint x s i)) (fun i => G.heat^[k] f (G.paint x s i))
      (fun i => G.heat^[k] h (G.paint x s i)) u v w (fun i _ => ih (G.paint x s i))

theorem cheb151 (hn : 0 < Fintype.card V) (k : ℕ) (s : G.State C)
    (f g : G.State C → ℝ) (u v : ℝ)
    (hp : ∀ z, u + v * g z ≤ (f z - G.heat^[k] f s)^2) :
    u + v * G.heat^[k] g s ≤ G.heat^[k] (fun z => (f z)^2) s - (G.heat^[k] f s)^2 := by
  let m := G.heat^[k] f s
  have h : ∀ z, u - m^2 + v * g z + 2*m * f z ≤ (f z)^2 := by
    intro z
    unfold m
    linarith only [hp z]
  have hh := affine_iter151 hn g f _ _ _ _ h k s
  unfold m at hh
  linarith only [hh]

theorem separate151 {V : Type} [Fintype V] {G : Network V} {q k : ℕ}
    (hn : 0 < Fintype.card V) {x y : G.State (Fin q)}
    {f : G.State (Fin q) → ℝ} {a B : ℝ} (ha : 0 < a)
    (hx : a ≤ G.heat^[k] f x) (hy : G.heat^[k] f y ≤ 0)
    (hb : 16*B < a^2)
    (hv : ∀ s, G.heat^[k] (fun z => (f z)^2) s - (G.heat^[k] f s)^2 ≤ B) :
    ∃ s : G.State (Fin q), ∃ A : Finset (G.State (Fin q)),
      1/4 < |G.heat^[k] (flag139 A) s - ∑ t ∈ A, G.uniform t| := by
  let A := univ.filter fun z => a/2 ≤ f z
  have he (z) : flag139 A z = if a/2 ≤ f z then 1 else 0 := by simp [flag139,A]
  have hl : a^2/4 + (-(a^2/4))*G.heat^[k] (flag139 A) x ≤ B := by
    refine (cheb151 hn k x f (flag139 A) _ _ ?_).trans (hv x)
    intro z
    rw [he]
    split
    · simpa using sq_nonneg (f z - G.heat^[k] f x)
    next hz =>
      have hs : a/2 ≤ G.heat^[k] f x - f z := by linarith only [hx,hz]
      have hh := pow_le_pow_left₀ (half_pos ha).le hs 2
      linarith only [hh]
  have hu : 0 + (a^2/4)*G.heat^[k] (flag139 A) y ≤ B := by
    refine (cheb151 hn k y f (flag139 A) _ _ ?_).trans (hv y)
    intro z
    rw [he]
    split
    next hz =>
      have hs : a/2 ≤ f z - G.heat^[k] f y := by linarith only [hy,hz]
      have hh := pow_le_pow_left₀ (half_pos ha).le hs 2
      linarith only [hh]
    · simpa using sq_nonneg (f z - G.heat^[k] f y)
  by_contra! h
  have hd : G.heat^[k] (flag139 A) x - G.heat^[k] (flag139 A) y ≤ 1/2 := by
    linarith only [(abs_le.mp (h x A)).2,(abs_le.mp (h y A)).1]
  linarith only [hl,hu,hb,mul_le_mul_of_nonneg_left hd (sq_nonneg a)]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cheb151
#print axioms PaperB.Overlap107.separate151
