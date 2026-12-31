module
public import Rates49
public import Operator49
public import Weights38

@[expose] public section

/-! The four actual corners of a marked move and a distant redraw.
All four comparisons use a single ordinary-list weight function.
The two terms at each end of the redraw are put together before
using reversibility. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Locality45 Moves49 Cutoff45
open Spectral45 Rates49 Redraw48
namespace Corners49
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K κ : ℝ} {x y z : V} {i : ↥(L x)}
    (H : Frame G L ℓ K) (J : Frame G (mark G L x i) ℓ K)

def Q (J : Frame G (mark G L x i) ℓ K) (z : V) (a : Centre48.Index V) :=
  tag (Centre48.J G (mark G L x i) ℓ x) (Centre48.ev J x z a) (Centre48.m J x z)

def pair (H : Frame G L ℓ K) (z : V) (u : ℝ) (f : LState G L → ℝ)
    (s t : Env G L x i) :=
  rate u x (src s) * |f (dst s) - f (src s)| *
    (Restore49.weight H (src s) x z * |f (src t) - f (src s)| +
     Restore49.weight H (dst s) x z * |f (dst t) - f (dst s)|)

def both (H : Frame G L ℓ K) (z y : V) (u : ℝ) (f : LState G L → ℝ)
    (s : Env G L x i) :=
  rate u x (src s) * |f (dst s) - f (src s)| *
    (Restore49.weight H (src s) x z * grad u f y (src s) +
     Restore49.weight H (dst s) x z * grad u f y (dst s))

lemma both_nn (z y : V) (u : ℝ) (f : LState G L → ℝ) (s : Env G L x i) :
    0 ≤ both H z y u f s :=
  mul_nonneg (mul_nonneg (nn _ _ _) (abs_nonneg _))
    (add_nonneg (mul_nonneg (Restore49.nn _ _ _ _) (grad_nn _ _ _ _))
      (mul_nonneg (Restore49.nn _ _ _ _) (grad_nn _ _ _ _)))

omit [Fintype V] in
lemma distant (far : ¬ reach G 32 x z) (hy : reach G 6 z y) : y ≠ x ∧ y ∉ G.nb x := by
  constructor
  · rintro rfl
    exact far (mono (by decide) (Bridge48.reverse hy))
  · intro h
    exact far (mono (by decide) (Bridge48.reverse (step hy h)))

omit [Fintype V] [Fintype C] in
lemma src_at {s t : Env G L x i} (h : atSite y s t) : atSite y (src s) (src t) := h

lemma dst_at_site {s t : Env G L x i} (h : atSite y s t) : atSite y (dst s) (dst t) := by
  intro v hv
  by_cases e : v = x
  · subst v; rw [dst_at, dst_at]
  rw [dst_off t e, dst_off s e, h _ hv]

lemma scale {s t : Env G L x i} (h : atSite y s t) (hy : y ∉ G.nb x) (u : ℝ) :
    rate u x (src t) = rate u x (src s) := by
  rw [rate, rate, same (src_at h) (fun e => hy ((G.sym x y).mpr e))]

lemma four (z : V) (u : ℝ) (f : LState G L → ℝ) (s t : Env G L x i)
    (hr : rate u x (src t) = rate u x (src s)) {q : ℝ} (hq : 0 ≤ q)
    (h₁ : q ≤ Restore49.weight H (src s) x z) (h₂ : q ≤ Restore49.weight H (dst s) x z)
    (h₃ : q ≤ Restore49.weight H (src t) x z) (h₄ : q ≤ Restore49.weight H (dst t) x z) :
    q * |field u f t ^ 2 - field u f s ^ 2| ≤ pair H z u f s t + pair H z u f t s := by
  have hc := Weights.four (h:=f (dst s) - f (src s)) (k:=f (dst t) - f (src t))
    (p:=f (src t) - f (src s)) (r:=f (dst t) - f (dst s)) hq h₁ h₂ h₃ h₄ (by ring)
  rw [abs_sub_comm, field_sq, field_sq, hr, ← mul_sub, abs_mul, abs_of_nonneg (nn _ _ _),
    mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hc (nn u x (src s))).trans_eq ?_
  rw [pair, pair, hr, abs_sub_comm (f (src s)) (f (src t)),
    abs_sub_comm (f (dst s)) (f (dst t))]
  ring

lemma site (hκ : 1 ≤ κ) (f : LState G L → ℝ) (z y : V) (hy : y ≠ x) (hy' : y ∉ G.nb x)
    (s : Env G L x i) :
    (∑ t, (experiment (mark G L x i) {y} (lim ℓ)).P s t * pair H z (κ*ℓ) f s t) ≤
      100 * κ * both H z y (κ*ℓ) f s := by
  have ha : act (mark G L x i) s y = act L (src s) y := there _ hy'
  have hd : act (mark G L x i) s y = act L (dst s) y :=
    ha.trans (same (only_x s) hy').symm
  have left := Rates49.site hκ H.pos f y s src (by rw [ha]; linarith)
    (fun _ => src_at) (fun _ _ => rfl)
  have right := Rates49.site hκ H.pos f y s dst (by rw [hd]; linarith)
    (fun _ => dst_at_site) (fun t _ => dst_off t hy)
  have h := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left left (Restore49.nn H (src s) x z))
    (mul_le_mul_of_nonneg_left right (Restore49.nn H (dst s) x z)))
    (mul_nonneg (nn (κ*ℓ) x (src s)) (abs_nonneg (f (dst s) - f (src s))))
  refine le_trans ?_ (h.trans_eq ?_)
  · simp only [pair, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => le_of_eq (by ring)
  · unfold both; ring

variable (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include hn hb he

theorem step_bound (far : ¬ reach G 32 x z) (a : Centre48.Index V)
    (hc : 0 < Centre48.coef J x z a) (u : ℝ) (f : LState G L → ℝ)
    (hy : y ∈ Graph48.block G x z a) (s t w : Env G L x i)
    (hp : 0 < (experiment (mark G L x i) {y} (lim ℓ)).P s t)
    (hw : ∀ v ∉ Graph48.block G x z a, w.1.val v = t.1.val v) :
    Q J z a w * |field u f t ^ 2 - field u f s ^ 2| ≤
      pair H z u f s t + pair H z u f t s := by
  have ht : atSite y s t := fun v hv =>
    (Telescope49.support (Telescope49.single G y) hp).1 v (by simpa using hv)
  have hq : 0 ≤ Q J z a w := mul_nonneg (mul_nonneg (Rare44.ind_nonneg _)
    (Centre48.nn_m _ _ _ _)) (Rare44.ind_nonneg _)
  have hs v (hv : v ∉ Graph48.block G x z a) : w.1.val v = s.1.val v :=
    (hw v hv).trans (ht v (fun e => hv (e.symm ▸ hy)))
  have cmp := fun r => Restore49.multiplier J hn hb he H far a hc w r
    (fun _ e => mark_eq i e)
  exact four H z u f s t (scale ht (distant far (Reach48.inside J a hc hy)).2 u) hq
    (cmp (src s) (fun v _ e => hs v e))
    (cmp (dst s) (fun v ne e => (hs v e).trans (dst_off s ne).symm))
    (cmp (src t) (fun v _ e => hw v e))
    (cmp (dst t) (fun v ne e => (hw v e).trans (dst_off t ne).symm))

theorem test (far : ¬ reach G 32 x z) (a : Centre48.Index V)
    (hc : 0 < Centre48.coef J x z a) (hκ : 1 ≤ κ) (f : LState G L → ℝ) :
    change (Rec45.centreDraw G (mark G L x i) ℓ x z a) (Q J z a)
        (field (x:=x) (i:=i) (κ*ℓ) f) ≤
      2 * (100 * κ) * ∑ y ∈ Near48.ball G 6 z, ∑ s : Env G L x i, both H z y (κ*ℓ) f s := by
  have hi : Indep G (Graph48.block G x z a) := by
    rcases a with _|⟨_,g,p⟩
    · exact Shape45.U_indep G z z x
    · exact Shape45.U_indep G g p x
  have eq : Rec45.centreDraw G (mark G L x i) ℓ x z a =
      experiment (G:=G) (mark G L x i) (Graph48.block G x z a) (lim ℓ) := by
    rcases a with _|⟨_,g,p⟩ <;> rfl
  rw [eq, mul_assoc]
  refine (Telescope49.block _ _ (fun _ => pair H z (κ*ℓ) f)
    (fun _ => mul_nonneg (mul_nonneg (Rare44.ind_nonneg _) (Centre48.nn_m _ _ _ _))
      (Rare44.ind_nonneg _)) (fun y hy => step_bound H J hn hb he far a hc _ f hy)
      hi Subset.rfl).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hk : 0 ≤ κ := by linarith
  have sub : Graph48.block G x z a ⊆ Near48.ball G 6 z :=
    fun v hv => mem_filter.mpr ⟨mem_univ _, Reach48.inside J a hc hv⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => sum_nonneg fun _ _ => both_nn _ _ _ _ _ _)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [mul_sum]
  have e := distant far (Reach48.inside J a hc hy)
  exact sum_le_sum fun s _ => site H hκ f z y e.1 e.2 s

end Corners49
#print axioms Corners49.four
#print axioms Corners49.step_bound
#print axioms Corners49.test
