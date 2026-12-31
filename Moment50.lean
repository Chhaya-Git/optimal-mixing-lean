module
public import Transport50

@[expose] public section

/-! Quantitative combination on a prescribed set. The remaining inputs
are a bound on the weighted empirical tail, a local square estimate
and a lower bound for incompatible changes at adjacent vertices. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Graph49 Forms50
open PaperB.Fibres Frame45 Spectral45 Flags.Secant.Adaptive Pins50 Transport50
namespace Moment50
set_option maxHeartbeats 1700000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ K κ c α δ : ℝ} {m h : ℕ}

def cross (u : ℝ) (f : LState G L → ℝ) (x y : V) (s t r : LState G L) :=
  rate u x s * (f t - f s) * (rate u y s * (f r - f s))

def conflict (u : ℝ) (f : LState G L → ℝ) :=
  ∑ x, ∑ y ∈ G.nb x, ∑ s, ∑ t ∈ choices x s, ∑ r ∈ choices y s,
    if t.1.val x = r.1.val y then cross u f x y s t r else 0

def squareBound (u α : ℝ) (f : LState G L → ℝ) (w : V → V → ℝ) : Prop :=
  diagonal u f / 4 + α * Derivative49.form u f w + conflict u f ≤ weighted u f w

def signedBound (u c α : ℝ) (f : LState G L → ℝ) (w : V → V → ℝ) : Prop :=
  -(c/2) * energy u f - α/2 * Derivative49.form u f w ≤ conflict u f

structure Inputs (ℓ κ c α : ℝ) (f : LState G L → ℝ) (w : V → V → ℝ) : Prop where
  emp : empirical (κ*ℓ) ℓ f ≤ 1/8 * energy (κ*ℓ) f
  square : squareBound (κ*ℓ) α f w
  sign : signedBound (κ*ℓ) c α f w

lemma finish {B S J E D p : ℝ} (hκ : 1 ≤ κ) (hc : 0 < c) (ha : α ≤ 1/2)
    (hk : 800 * κ * c ≤ α) (hs : 0 ≤ S) (hd : 0 ≤ D)
    (hl : 7/8 * E ≤ p + 4 * κ * S + 300 * κ * D) (hp : p ≤ 1/8 * E)
    (hb : S/4 + α * D + J ≤ B) (hj : -(c/2) * E - α/2 * D ≤ J) :
    c/2 * E ≤ B := by
  have h : E ≤ 400 * κ * (S+D) := by
    linarith only [hl,hp,mul_nonneg (by linarith : 0 ≤ κ) hs]
  have he : c * E ≤ α/2 * (S+D) := by
    linarith only [mul_le_mul_of_nonneg_left h hc.le, mul_le_mul_of_nonneg_right hk (add_nonneg hs hd)]
  linarith only [hb,hj,he,mul_le_mul_of_nonneg_right ha hs]

lemma diag_nn (u : ℝ) (f : LState G L → ℝ) : 0 ≤ diagonal u f := by
  rw [diagonal_eq]; positivity

lemma deriv_nn (u : ℝ) (f : LState G L → ℝ) (w : V → V → ℝ) (hw : ∀ x y, 0 ≤ w x y) :
    0 ≤ Derivative49.form u f w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (hw _ _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (nn _ _ _) (sq_nonneg _))

def weights (A : Network V) (U : Finset V) (q : ℕ) (ℓ : ℝ) :=
  Feasible49.weight A (free A U) q ℓ

def Target (A : Network V) (U : Finset V) (ℓ κ c α δ : ℝ) (i : A.State C) (f : A.State C → ℝ) :=
  let g := pull U i f
  let n := (Fintype.card (Space A U i):ℝ)
  energy (κ*ℓ) g = 2*n → second (κ*ℓ) g ≤ n*δ →
    Inputs ℓ κ c α g (weights A U (Fintype.card C) ℓ)

variable (H : Frame A (fun _ => (univ : Finset C)) ℓ K)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear A (exp ℓ)) (he : expansion A (exp ℓ))
    (hh : (h:ℝ) ≤ ℓ^2) (hm : 4 * exp ℓ ^ 2 ≤ m)
    (hκ : 1 ≤ κ) (hk : κ ≤ ℓ^4) (hc : 0 < c)
    (ha : α ≤ 1/2) (hsmall : 800 * κ * c ≤ α)
    (U : Finset V) (hU : sparseClosed A.nb h Uᶜ)
include H hn hb he hh hm hκ hk hc ha hsmall hU

theorem local_test (i : A.State C) (f : A.State C → ℝ) (p : Target A U ℓ κ c α δ i f)
    (h1 : fibreMean (A.pin U) A.uniform (A.pin U i)
      (Flags.Secant.Adaptive.Fibre.energyAt A.uniform (A.siteLaw C (κ*ℓ)) U f) = 1)
    (h2 : fibreMean (A.pin U) A.uniform (A.pin U i)
      (Flags.Secant.Adaptive.Fibre.squareAt A.uniform (A.siteLaw C (κ*ℓ)) U f) ≤ δ) :
    c ≤ fibreMean (A.pin U) A.uniform (A.pin U i)
      (Flags.Secant.Adaptive.Fibre.weightAt A.uniform (A.siteLaw C (κ*ℓ)) U
        (weights A U (Fintype.card C) ℓ) f) := by
  let n := (Fintype.card (Space A U i):ℝ)
  let g := pull U i f
  let w := weights A U (Fintype.card C) ℓ
  have hn' : 0 < n := by
    have e : Nonempty (Space A U i) :=
      ⟨Pins50.lift A U i ⟨i,rfl⟩ (fun v => i.val v)⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have e : energy (κ*ℓ) g = 2*n := by rw [energy_eq,h1,mul_one]
  have d : second (κ*ℓ) g ≤ n*δ := by
    rw [square_eq]; exact mul_le_mul_of_nonneg_left h2 hn'.le
  have inp := p e d
  have H' := Pins50.frame A U i H hU hh
  have b' := bilinear_mono (Pins50.sub A U) hb
  have e' := expansion_mono (Pins50.sub A U) he
  have ban := Pins50.bans A U i hU hh (by linarith [H.min])
  have hlist := (List49.list H' hn b' e' ban (Pins50.sub A U) hκ hk H.deg hm).2 g
  have hw : ∀ x y, 0 ≤ w x y := Feasible49.nonneg H' A
  have h := finish hκ hc ha hsmall (diag_nn (κ*ℓ) g) (deriv_nn (κ*ℓ) g w hw)
    hlist inp.emp inp.square inp.sign
  change c/2 * energy (κ*ℓ) g ≤ weighted (κ*ℓ) (pull U i f) w at h
  rw [e, weighted_eq] at h
  apply le_of_mul_le_mul_left _ hn'
  exact (show n*c = c/2*(2*n) by ring).trans_le h

variable [Nonempty (A.State C)]

theorem test (p : ∀ (i : A.State C) f, Target A U ℓ κ c α δ i f) :
    let w := weights A U (Fintype.card C) ℓ
    feasible A.near U m w ∧
      Flags.Secant.Adaptive.Fibre.lowTest A.uniform (A.siteLaw C (κ*ℓ)) U (A.pin U) w c δ := by
  obtain ⟨j⟩ := ‹Nonempty (A.State C)›
  have H' := Pins50.frame A U j H hU hh
  refine ⟨Feasible49.feasible_weight H' (Budget49.bound H' hκ hk).1 H.deg
    ((Budget49.bound H' hκ hk).2.2.trans hm) U,?_⟩
  intro a hpos f h1 h2
  obtain ⟨i,hi⟩ : ∃ i : A.State C, A.pin U i = a := by
    by_contra! h
    simp [fibreMass,h] at hpos
  subst a
  exact local_test H hn hb he hh hm hκ hk hc ha hsmall U hU i f (p i f) h1 h2

end Moment50
#print axioms Moment50.finish
#print axioms Moment50.local_test
#print axioms Moment50.test
