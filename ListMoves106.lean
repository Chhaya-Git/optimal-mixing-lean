module
public import ListOperator106
public import ListLocal106

@[expose] public section

/-! The four actual corners of a marked move and a distant redraw.
All four comparisons use a single ordinary-list weight function.
The two terms at each end of the redraw are put together before
using reversibility. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Locality45 Moves49 Cutoff45
open Spectral45 Rates49 Redraw48
namespace HighListCorners106
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K κ : ℝ} {x y z : V} {i : ↥(L x)}
    (H : High105.Frame G L ℓ K) (J : High105.Frame G (mark G L x i) ℓ K)

def Q (J : High105.Frame G (mark G L x i) ℓ K) (z : V) (a : HighListCentre106.Index V) :=
  tag (HighListCentre106.J G (mark G L x i) ℓ K x) (HighListCentre106.ev J x z a) (HighListCentre106.m J x z)

def pair (H : High105.Frame G L ℓ K) (z : V) (u : ℝ) (f : LState G L → ℝ)
    (s t : Env G L x i) :=
  rate u x (src s) * |f (dst s) - f (src s)| *
    (HighListRestore106.weight H (src s) x z * |f (src t) - f (src s)| +
     HighListRestore106.weight H (dst s) x z * |f (dst t) - f (dst s)|)

def both (H : High105.Frame G L ℓ K) (z y : V) (u : ℝ) (f : LState G L → ℝ)
    (s : Env G L x i) :=
  rate u x (src s) * |f (dst s) - f (src s)| *
    (HighListRestore106.weight H (src s) x z * grad u f y (src s) +
     HighListRestore106.weight H (dst s) x z * grad u f y (dst s))

lemma both_nn (z y : V) (u : ℝ) (f : LState G L → ℝ) (s : Env G L x i) :
    0 ≤ both H z y u f s :=
  mul_nonneg (mul_nonneg (nn _ _ _) (abs_nonneg _))
    (add_nonneg (mul_nonneg (HighListRestore106.nn _ _ _ _) (grad_nn _ _ _ _))
      (mul_nonneg (HighListRestore106.nn _ _ _ _) (grad_nn _ _ _ _)))

open Corners49 (distant src_at dst_at_site scale)

lemma four (z : V) (u : ℝ) (f : LState G L → ℝ) (s t : Env G L x i)
    (hr : rate u x (src t) = rate u x (src s)) {q : ℝ} (hq : 0 ≤ q)
    (h₁ : q ≤ HighListRestore106.weight H (src s) x z) (h₂ : q ≤ HighListRestore106.weight H (dst s) x z)
    (h₃ : q ≤ HighListRestore106.weight H (src t) x z) (h₄ : q ≤ HighListRestore106.weight H (dst t) x z) :
    q * |field u f t ^ 2 - field u f s ^ 2| ≤ pair H z u f s t + pair H z u f t s := by
  have hc := Weights.four (h:=f (dst s) - f (src s)) (k:=f (dst t) - f (src t))
    (p:=f (src t) - f (src s)) (r:=f (dst t) - f (dst s)) hq h₁ h₂ h₃ h₄ (by ring)
  rw [abs_sub_comm, field_sq, field_sq, hr, ← mul_sub, abs_mul, abs_of_nonneg (nn _ _ _),
    mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hc (nn u x (src s))).trans_eq ?_
  rw [pair, pair, hr, abs_sub_comm (f (src s)) (f (src t)),
    abs_sub_comm (f (dst s)) (f (dst t))]
  ring

/-- Raising the minimum list size can only discard a single-site update.
This compares the redraw at cutoff K with the rate estimate at κℓ. -/
lemma redraw_le {m n : ℕ} (h : m ≤ n) (y : V) (s : LState G L)
    (φ : LState G L → ℝ) (h₀ : φ s = 0) (hnn : ∀ t, 0 ≤ φ t) :
    (∑ t, (experiment L {y} n).P s t * φ t) ≤ ∑ t, (experiment L {y} m).P s t * φ t := by
  refine sum_le_sum fun t _ => ?_
  rcases ((experiment L {y} n).nonneg s t).eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
    exact mul_nonneg ((experiment _ _ _).nonneg _ _) (hnn t)
  have hs := Telescope49.support (Telescope49.single G y) hp
  by_cases he : skip L n s y
  · have hv := hs.2 y (mem_singleton_self _)
    rw [eff,ite_eq_left he,mem_singleton] at hv
    have ht : atSite y s t := fun v h => hs.1 v (by simpa using h)
    have eq := same_colour ht (show atSite y s s from fun _ _ => rfl) hv
    rw [eq,h₀,mul_zero,mul_zero]
  have hm : ¬skip L m s y := fun hh => he (lt_of_lt_of_le hh h)
  have heq : eff L n s y = eff L m s y := by
    rw [eff,ite_eq_right he,eff,ite_eq_right hm]
  rw [Split45.P_form L _ (Telescope49.single G y),Split45.P_form L _ (Telescope49.single G y)]
  simp [heq]

lemma site (hκ : 1 ≤ κ) (f : LState G L → ℝ) (z y : V) (hy : y ≠ x) (hy' : y ∉ G.nb x)
    (s : Env G L x i) :
    (∑ t, (experiment (mark G L x i) {y} (lim K)).P s t * pair H z (κ*ℓ) f s t) ≤
      100 * κ * both H z y (κ*ℓ) f s := by
  have hlim : lim ℓ ≤ lim K := Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (by linarith only [H.scale,H.pos] : ℓ ≤ K) (by norm_num))
  refine le_trans (redraw_le hlim y s (pair H z (κ*ℓ) f s) ?_ ?_) ?_
  · simp [pair]
  · exact fun _ => mul_nonneg (mul_nonneg (nn _ _ _) (abs_nonneg _))
      (add_nonneg (mul_nonneg (HighListRestore106.nn _ _ _ _) (abs_nonneg _))
        (mul_nonneg (HighListRestore106.nn _ _ _ _) (abs_nonneg _)))
  have ha : act (mark G L x i) s y = act L (src s) y := there _ hy'
  have hd : act (mark G L x i) s y = act L (dst s) y :=
    ha.trans (same (only_x s) hy').symm
  have left := Rates49.site hκ H.pos f y s src (by rw [ha]; linarith)
    (fun _ => src_at) (fun _ _ => rfl)
  have right := Rates49.site hκ H.pos f y s dst (by rw [hd]; linarith)
    (fun _ => dst_at_site) (fun t _ => dst_off t hy)
  have h := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left left (HighListRestore106.nn H (src s) x z))
    (mul_le_mul_of_nonneg_left right (HighListRestore106.nn H (dst s) x z)))
    (mul_nonneg (nn (κ*ℓ) x (src s)) (abs_nonneg (f (dst s) - f (src s))))
  refine le_trans ?_ (h.trans_eq ?_)
  · simp only [pair, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => le_of_eq (by ring)
  · unfold both; ring

variable (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include hn hb he

theorem step_bound (far : ¬ reach G 32 x z) (a : HighListCentre106.Index V)
    (u : ℝ) (f : LState G L → ℝ)
    (hy : y ∈ Shape45.U G z z x) (s t w : Env G L x i)
    (hp : 0 < (experiment (mark G L x i) {y} (lim K)).P s t)
    (hw : ∀ v ∉ Shape45.U G z z x, w.1.val v = t.1.val v) :
    Q J z a w * |field u f t ^ 2 - field u f s ^ 2| ≤
      pair H z u f s t + pair H z u f t s := by
  have ht : atSite y s t := fun v hv =>
    (Telescope49.support (Telescope49.single G y) hp).1 v (by simpa using hv)
  have hq : 0 ≤ Q J z a w := mul_nonneg (mul_nonneg (Rare44.ind_nonneg _)
    (HighListCentre106.nn_m _ _ _ _)) (Rare44.ind_nonneg _)
  have hs v (hv : v ∉ Shape45.U G z z x) : w.1.val v = s.1.val v :=
    (hw v hv).trans (ht v (fun e => hv (e.symm ▸ hy)))
  have cmp := fun r => HighListRestore106.multiplier J hn hb he H far a w r
    (fun _ e => mark_eq i e)
  exact four H z u f s t (scale ht (distant far (HighListReach106.inside hy)).2 u) hq
    (cmp (src s) (fun v _ e => hs v e))
    (cmp (dst s) (fun v ne e => (hs v e).trans (dst_off s ne).symm))
    (cmp (src t) (fun v _ e => hw v e))
    (cmp (dst t) (fun v ne e => (hw v e).trans (dst_off t ne).symm))

theorem test (far : ¬ reach G 32 x z) (a : HighListCentre106.Index V)
    (hκ : 1 ≤ κ) (f : LState G L → ℝ) :
    change (High105.centreDraw G (mark G L x i) K x z a) (Q J z a)
        (field (x:=x) (i:=i) (κ*ℓ) f) ≤
      2 * (100 * κ) * ∑ y ∈ Near48.ball G 6 z, ∑ s : Env G L x i, both H z y (κ*ℓ) f s := by
  have hi := Shape45.U_indep G z z x
  have eq : High105.centreDraw G (mark G L x i) K x z a =
      experiment (G:=G) (mark G L x i) (Shape45.U G z z x) (lim K) := rfl
  rw [eq, mul_assoc]
  refine (Telescope49.block _ _ (fun _ => pair H z (κ*ℓ) f)
    (fun _ => mul_nonneg (mul_nonneg (Rare44.ind_nonneg _) (HighListCentre106.nn_m _ _ _ _))
      (Rare44.ind_nonneg _)) (fun y hy => step_bound H J hn hb he far a _ f hy)
      hi Subset.rfl).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hk : 0 ≤ κ := by linarith
  have sub : Shape45.U G z z x ⊆ Near48.ball G 6 z :=
    fun v hv => mem_filter.mpr ⟨mem_univ _, HighListReach106.inside hv⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => sum_nonneg fun _ _ => both_nn _ _ _ _ _ _)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [mul_sum]
  have e := distant far (HighListReach106.inside hy)
  exact sum_le_sum fun s _ => site H hκ f z y e.1 e.2 s

end HighListCorners106
end

/-! Sum the actual discrepancy terms over all centres, tests and
directed moves. The incidence matrix for the six-step ball is paid
for once. The estimates are unnormalised counts. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Frame45 Locality45 Moves49 Cutoff45
open Spectral45 Rates49 Redraw48 HighListCorners106
namespace HighListDistant106
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K κ : ℝ} {x y z : V} {i : ↥(L x)}
    (H : High105.Frame G L ℓ K) (J : High105.Frame G (mark G L x i) ℓ K)

def near (H : High105.Frame G L ℓ K) (x : V) (F : LState G L → ℝ) :=
  2 * ∑ z ∈ Near48.ball G 32 x, ∑ a, HighListCentre106.coef H x z a *
    (Near48.W G ℓ 32 x z * (exp (-Terminal48.b ℓ) / Terminal48.b ℓ * normSq F +
      Graph48.rate (Fintype.card C) ℓ * Graph48.localSum L K F (Shape45.U G z z x)))

def far (H : High105.Frame G L ℓ K) (x : V) (F : LState G L → ℝ) :=
  2 * ∑ z ∈ univ \ Near48.ball G 32 x, ∑ a, HighListCentre106.coef H x z a *
    change (High105.centreDraw G L K x z a)
      (tag (HighListCentre106.J G L ℓ K x) (HighListCentre106.ev H x z a) (HighListCentre106.m H x z)) F

lemma parts (x : V) (F : LState G L → ℝ) :
    HighListLocal106.centres H x F (Near48.ball G 32 x) (Near48.W G ℓ 32 x) =
      near H x F + far H x F := by
  rw [HighListLocal106.centres, near, far, ← mul_add, ← sum_sdiff (subset_univ (Near48.ball G 32 x)), add_comm (∑ _ ∈ univ \ Near48.ball G 32 x, _)]
  refine congrArg (2 * ·) (congrArg₂ (· + ·) (sum_congr rfl fun z hz =>
    sum_congr rfl fun _ _ => ?_) (sum_congr rfl fun z hz => sum_congr rfl fun _ _ => ?_))
  · rw [ite_eq_left hz]
  · rw [ite_eq_right (mem_sdiff.mp hz).2]

def charge (H : High105.Frame G L ℓ K) (u : ℝ) (f : LState G L → ℝ) (x : V) (i : ↥(L x)) :=
  ∑ z, ∑ y ∈ Near48.ball G 6 z, ∑ s : Env G L x i, both H z y u f s

open Distant49 (price penalty price_nn)

lemma collapse (u : ℝ) (f : LState G L → ℝ) (x : V) :
    (∑ i : ↥(L x), charge H u f x i) =
      2 * ∑ s, grad u f x s * ∑ z, HighListRestore106.weight H s x z *
        ∑ y ∈ Near48.ball G 6 z, grad u f y s := by
  rw [show (∑ i : ↥(L x), charge H u f x i) =
      ∑ i : ↥(L x), ∑ z, ∑ y ∈ Near48.ball G 6 z, ∑ s : Env G L x i, both H z y u f s
      from rfl, sum_comm]
  have e (z y : V) :
      (∑ i : ↥(L x), ∑ s : Env G L x i, both H z y u f s) =
      2 * ∑ s, grad u f x s * (HighListRestore106.weight H s x z * grad u f y s) :=
    endpoints u f (fun s => HighListRestore106.weight H s x z * grad u f y s) x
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
  exact (HighListOperator106.quadratic H hn hb he s (fun x => grad u f x s)).trans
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
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((HighListCentre106.coef_sum J x z).trans (show 1 ≤ Centre48.limit ℓ by
    unfold Centre48.limit; exact le_add_of_nonneg_right (by positivity)))
    (mul_nonneg (by positivity) (hB z)))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rcases (HighListCentre106.nn_coef J x z a).eq_or_lt with h0|ha
  · rw [← h0, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (test H J hn hb he hfar a hκ f) ha.le

/-- This is the entire second summand of 'parts', summed over moves.
The frame for a marked graph is constructed by 'HighMoves106.frame'. -/
theorem aggregate (hκ : 1 ≤ κ) (f : LState G L → ℝ)
    (hban : ∀ y, ((univ \ L y).card : ℝ) + 1 ≤ ℓ^2) :
    (∑ x, ∑ i : ↥(L x), far (HighMoves106.frame H hban x i) x (field (x:=x) (i:=i) (κ*ℓ) f)) ≤
      penalty ℓ κ * energy (κ*ℓ) f := by
  rw [penalty, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (all_charges H hn hb he (κ*ℓ) f) (price_nn ℓ hκ))
  simp only [mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun i _ => fixed H (HighMoves106.frame H hban x i) hn hb he hκ f

end HighListDistant106
end

#print axioms HighListCorners106.redraw_le
#print axioms HighListCorners106.test
#print axioms HighListDistant106.aggregate
