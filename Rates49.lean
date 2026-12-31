module
public import Moves49

@[expose] public section

/-! Rates, single-site increments and their sums. The rate used in
the square-root field is always that of the ordinary list graph. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Locality45 Moves49 Cutoff45
namespace Rates49
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ κ : ℝ} {x y z : V} {i : ↥(L x)}

def rate (u : ℝ) (x : V) (s : LState G L) := 1 / max u ((act L s x).card : ℝ)

def grad (u : ℝ) (f : LState G L → ℝ) (x : V) (s : LState G L) :=
  ∑ t ∈ choices x s, rate u x s * |f t - f s|

def energy (u : ℝ) (f : LState G L → ℝ) :=
  ∑ s, ∑ x, ∑ t ∈ choices x s, rate u x s * (f t - f s)^2

def field (u : ℝ) (f : LState G L → ℝ) (s : Env G L x i) :=
  Real.sqrt (rate u x (src s)) * (f (dst s) - f (src s))

lemma size (s : LState G L) (x : V) : 0 < ((act L s x).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem_act_self _ _ _⟩)

lemma nn (u : ℝ) (x : V) (s : LState G L) : 0 ≤ rate u x s :=
  div_nonneg zero_le_one ((size s x).le.trans (le_max_right _ _))

lemma grad_nn (u : ℝ) (f : LState G L → ℝ) (x : V) (s : LState G L) :
    0 ≤ grad u f x s := sum_nonneg fun _ _ => mul_nonneg (nn _ _ _) (abs_nonneg _)

lemma field_sq (u : ℝ) (f : LState G L → ℝ) (s : Env G L x i) :
    field u f s ^ 2 = rate u x (src s) * (f (dst s) - f (src s))^2 := by
  rw [field, mul_pow, Real.sq_sqrt (nn _ _ _)]

theorem total (u : ℝ) (f : LState G L → ℝ) :
    (∑ x, ∑ i : ↥(L x), Redraw48.normSq (field (x:=x) (i:=i) u f)) = energy u f := by
  rw [energy, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [Redraw48.normSq, field_sq]
  exact moves x (fun s t => rate u x s * (f t - f s)^2)

theorem grad_sq (u : ℝ) (f : LState G L → ℝ) (s : LState G L) (x : V) :
    grad u f x s ^ 2 ≤ ∑ t ∈ choices x s, rate u x s * (f t - f s)^2 := by
  have h := Matrix49.row (choices x s) (fun _ => rate u x s) (fun t => |f t - f s|)
    (fun _ _ => nn u x s)
  simp only [sum_const, nsmul_eq_mul, Moves49.card, sq_abs] at h
  refine h.trans (mul_le_of_le_one_left
    (sum_nonneg fun _ _ => mul_nonneg (nn _ _ _) (sq_nonneg _)) ?_)
  rw [rate, ← mul_div_assoc, mul_one, div_le_one ((size s x).trans_le (le_max_right _ _))]
  exact le_max_right _ _

lemma reversal (x : V) (f : LState G L → LState G L → ℝ) :
    (∑ s, ∑ t ∈ choices x s, f s t) = ∑ s, ∑ t ∈ choices x s, f t s := by
  simp only [choices, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [show atSite x t s ↔ atSite x s t from ⟨at_symm, at_symm⟩]

theorem endpoints (u : ℝ) (f b : LState G L → ℝ) (x : V) :
    (∑ i : ↥(L x), ∑ s : Env G L x i, rate u x (src s) * |f (dst s) - f (src s)| *
      (b (src s) + b (dst s))) =
      2 * ∑ s, grad u f x s * b s := by
  rw [moves x (fun s t => rate u x s * |f t - f s| * (b s + b t))]
  have eq : (∑ s, ∑ t ∈ choices x s, rate u x s * |f t - f s| * b t) =
      ∑ s, ∑ t ∈ choices x s, rate u x s * |f t - f s| * b s := by
    rw [reversal x (fun s t => rate u x s * |f t - f s| * b t)]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t ht => ?_
    rw [rate, same ((mem_choices _ _ _).mp ht) (G.loopless x), abs_sub_comm]
    rfl
  simp only [mul_add, sum_add_distrib, eq, grad, sum_mul, two_mul]

lemma cap (hκ : 1 ≤ κ) (hl : 0 < ℓ) {p a : ℝ} (hp : 1 ≤ p) (hact : 1 / 100 * ℓ ≤ p)
    (ha : a ≤ p+1) :
    1 / p ≤ 100 * κ * (1 / max (κ * ℓ) a) := by
  have hp' : 0 < p := by linarith
  have hk : 0 ≤ κ := by linarith
  have h : max (κ * ℓ) a ≤ 100 * κ * p :=
    max_le (by linarith only [mul_le_mul_of_nonneg_left hact hk])
      (by linarith only [ha,hp,mul_le_mul_of_nonneg_right hκ hp'.le])
  have h' : 0 < max (κ * ℓ) a := by
    exact lt_max_of_lt_left (mul_pos (by linarith) hl)
  rw [← mul_div_assoc, div_le_div_iff₀ hp' h']
  linarith

/-- A skipped site has zero cost. For a nontrivial step we can sum
over all neighbours in the ordinary list space, using an injection
only on the support of this site's transition law. -/
theorem site {L' : V → Finset C} (hκ : 1 ≤ κ) (hl : 0 < ℓ)
    (f : LState G L → ℝ) (y : V) (s : LState G L')
    (φ : LState G L' → LState G L)
    (ha : ((act L (φ s) y).card : ℝ) ≤ (act L' s y).card + (1:ℝ))
    (hm : ∀ t, atSite y s t → atSite y (φ s) (φ t))
    (hinj : ∀ t, atSite y s t → (φ t).1.val y = t.1.val y) :
    ∑ t, (experiment L' {y} (lim ℓ)).P s t * |f (φ t) - f (φ s)| ≤
      100 * κ * grad (κ*ℓ) f y (φ s) := by
  let P := (experiment (G:=G) L' {y} (lim ℓ)).P s
  let A := univ.filter fun t => 0 < P t
  have supp t (ht : t ∈ A) := Telescope49.support (Telescope49.single G y)
    (s:=s) (t:=t) (m:=lim ℓ) (mem_filter.mp ht).2
  have ht t (h : t ∈ A) : atSite y s t :=
    fun v hv => (supp t h).1 v (by simpa using hv)
  have hem : Set.InjOn φ ↑A := by
    intro t h u h' e
    exact same_colour (ht _ h) (ht _ h') ((hinj t (ht _ h)).symm.trans
      ((congrArg (fun v => v.1.val y) e).trans (hinj u (ht _ h'))))
  have sub : A.image φ ⊆ choices y (φ s) := by
    intro t h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact (mem_choices _ _ _).mpr (hm _ (ht _ hu))
  have hκ' : 0 ≤ κ := by linarith
  unfold grad
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => mul_nonneg (nn _ _ _) (abs_nonneg _))) (by positivity))
  rw [sum_image hem, mul_sum]
  refine le_trans (sum_subset (s₁:=A) (subset_univ _) ?_).symm.le ?_
  · intro t _ h
    have hp : (experiment L' {y} (lim ℓ)).P s t = 0 := by
      exact le_antisymm (le_of_not_gt (fun he => h (mem_filter.mpr ⟨mem_univ _, he⟩)))
        ((experiment _ _ _).nonneg _ _)
    rw [hp, zero_mul]
  · refine sum_le_sum fun t h => ?_
    rw [← mul_assoc]
    by_cases hs : skip L' (lim ℓ) s y
    · have he := (supp _ h).2 y (mem_singleton_self _)
      rw [eff, ite_eq_left hs, mem_singleton] at he
      have e := same_colour (ht t h) (show atSite y s s from fun _ _ => rfl) he
      rw [e, sub_self, abs_zero, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [Split45.P_form L' _ (Telescope49.single G y), Rare44.ind_pos (supp _ h),
        prod_singleton, eff, ite_eq_right hs]
      exact cap hκ hl (by exact_mod_cast card_pos.mpr ⟨_,mem_act_self L' s y⟩)
        (active.mp (not_lt.mp hs)) ha

end Rates49
#print axioms Rates49.total
#print axioms Rates49.grad_sq
#print axioms Rates49.endpoints
#print axioms Rates49.site
