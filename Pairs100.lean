module
public import Relative37
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! A scalar relative estimate for symmetric redraws. All sums use
counting measure. The kernel can itself include the random mask. -/
noncomputable section
open scoped Classical
open Finset
namespace PaperB.Redraw93

variable {V Ω : Type*} [Fintype V] [Fintype Ω]

def seen100 (Y : V → Ω → ℝ) (s : Ω) := ∑ v, Y v s

def predicted100 (K : V → Ω → Ω → ℝ) (Y : V → Ω → ℝ) (s : Ω) :=
  ∑ v, ∑ t, K v s t * Y v t

def drift100 (K : V → Ω → Ω → ℝ) (Y : V → Ω → ℝ) (s : Ω) :=
  seen100 Y s - predicted100 K Y s

def height100 (K : V → Ω → Ω → ℝ) (Y : V → Ω → ℝ) (s : Ω) :=
  seen100 Y s + predicted100 K Y s

def edge100 (K : Ω → Ω → ℝ) (F : Ω → ℝ) :=
  ∑ s, ∑ t, K s t / 2 * (F s - F t)^2

private lemma sym100 (K : Ω → Ω → ℝ) (hsym : ∀ s t, K s t = K t s)
    (f : Ω → Ω → ℝ) :
    ∑ s, ∑ t, K s t / 2 * (f s t + f t s) = ∑ s, ∑ t, K s t * f s t := by
  have h : ∑ s, ∑ t, K s t * f t s = ∑ s, ∑ t, K s t * f s t := by
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [hsym t s]
  have hh (k a b : ℝ) : k / 2 * (a+b) = (k*a+k*b)*(2:ℝ)⁻¹ := by ring
  simp only [hh, ← sum_mul, sum_add_distrib, h]
  ring

private lemma centre100 (K : Ω → Ω → ℝ) (hrow : ∀ s, ∑ t, K s t = 1)
    (hsym : ∀ s t, K s t = K t s) (Y F : Ω → ℝ) :
    (∑ s, ∑ t, K s t / 2 * ((Y s - Y t) * (F s - F t))) =
      ∑ s, (Y s - ∑ t, K s t * Y t) * F s := by
  refine Eq.trans ?_ ((sym100 K hsym (fun s t => (Y s - Y t)*F s)).trans ?_)
  · exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  apply sum_congr rfl
  intro s _
  simp only [← mul_assoc, ← sum_mul, mul_sub, sum_sub_distrib, hrow, one_mul]

private lemma load100 (K : Ω → Ω → ℝ) (hK : ∀ s t, 0 ≤ K s t)
    (hrow : ∀ s, ∑ t, K s t = 1) (hsym : ∀ s t, K s t = K t s) (Y F : Ω → ℝ)
    (hY : ∀ s, 0 ≤ Y s) (hF : ∀ s, 0 ≤ F s) :
    (∑ s, ∑ t, K s t / 2 * (|Y s - Y t| * (F s + F t))) ≤
      ∑ s, (Y s + ∑ t, K s t * Y t) * F s := by
  refine le_trans (le_of_eq (Eq.trans ?_ (sym100 K hsym (fun s t => |Y s - Y t| * F s)))) ?_
  · exact (sum_congr rfl fun s _ => sum_congr rfl fun t _ => by
      rw [abs_sub_comm (Y t), mul_add])
  apply sum_le_sum
  intro s _
  calc
    _ ≤ ∑ t, K s t * ((Y s + Y t) * F s) := by
      refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ?_ (hF s)) (hK s t)
      simpa only [abs_of_nonneg (hY s),abs_of_nonneg (hY t)] using abs_sub (Y s) (Y t)
    _ = _ := by
      simp only [← mul_assoc, ← sum_mul, mul_add, sum_add_distrib, hrow, one_mul]

private abbrev Support100 (K : V → Ω → Ω → ℝ) :=
  {z : V × Ω × Ω // 0 < K z.1 z.2.1 z.2.2}

private lemma sum100 (K : V → Ω → Ω → ℝ) (hK : ∀ v s t, 0 ≤ K v s t)
    (f : V → Ω → Ω → ℝ) :
    (∑ z : Support100 K, K z.val.1 z.val.2.1 z.val.2.2 / 2 *
      f z.val.1 z.val.2.1 z.val.2.2) =
      ∑ v, ∑ s, ∑ t, K v s t / 2 * f v s t := by
  let P (z : V × Ω × Ω) := 0 < K z.1 z.2.1 z.2.2
  let g (z : V × Ω × Ω) := K z.1 z.2.1 z.2.2 / 2 * f z.1 z.2.1 z.2.2
  have h : ∑ z ∈ univ.filter P, g z = ∑ z, g z := by
    apply sum_subset (filter_subset _ _)
    intro z hz h'
    have he := le_antisymm (le_of_not_gt (fun hp : P z => h' (mem_filter.mpr ⟨hz,hp⟩)))
      (hK z.1 z.2.1 z.2.2)
    simp [g,he]
  refine Eq.trans (sum_subtype (p:=P) (univ.filter P) (by simp) g).symm (h.trans ?_)
  simp only [Fintype.sum_prod_type,g]

/-- The scalar estimate for a finite family of reversible kernels on
the uniform law. The oscillation condition only concerns actual transitions.
When the height vanishes the quotient is zero in Lean. -/
theorem pairs100 (K : V → Ω → Ω → ℝ) (Y : V → Ω → ℝ)
    (hK : ∀ v s t, 0 ≤ K v s t) (hrow : ∀ v s, ∑ t, K v s t = 1)
    (hsym : ∀ v s t, K v s t = K v t s)
    (hY : ∀ v s, 0 ≤ Y v s ∧ Y v s ≤ 1)
    {e : ℝ} (he : 0 ≤ e)
    (hosc : ∀ v s t, 0 < K v s t →
      |drift100 K Y s - drift100 K Y t| + |height100 K Y s - height100 K Y t| ≤ e)
    (F : Ω → ℝ) :
    ∑ s, F s ^ 2 * drift100 K Y s ^ 2 / height100 K Y s ≤
      4 * (∑ v, edge100 (K v) F) + e * ∑ s, F s ^ 2 := by
  let w := fun z : Support100 K => K z.val.1 z.val.2.1 z.val.2.2 / 2
  let R := fun z : Support100 K => Y z.val.1 z.val.2.1 - Y z.val.1 z.val.2.2
  let x := fun z : Support100 K => z.val.2.1
  let y := fun z : Support100 K => z.val.2.2
  have ht (s : Ω) : |drift100 K Y s| ≤ height100 K Y s := by
    have ha : 0 ≤ seen100 Y s := sum_nonneg fun v _ => (hY v s).1
    have hb : 0 ≤ predicted100 K Y s :=
      sum_nonneg fun v _ => sum_nonneg fun t _ => mul_nonneg (hK v s t) (hY v t).1
    simpa only [drift100,height100,abs_of_nonneg ha,abs_of_nonneg hb] using abs_sub (seen100 Y s) (predicted100 K Y s)
  have hr (z : Support100 K) : |R z| ≤ 2 := by
    unfold R
    rw [abs_le]
    constructor <;> linarith only [hY z.val.1 z.val.2.1,hY z.val.1 z.val.2.2]
  have hc (f : Ω → ℝ) : ∑ z, w z * (R z * (f (x z) - f (y z))) =
      ∑ i, (1:ℝ) * (drift100 K Y i * f i) := by
    refine (sum100 K hK (fun v s t => (Y v s-Y v t)*(f s-f t))).trans ?_
    simp_rw [fun v => centre100 (K v) (hrow v) (hsym v) (Y v) f]
    rw [sum_comm]
    simp only [one_mul,drift100,seen100,predicted100,← sum_sub_distrib,sum_mul]
  have hl (f : Ω → ℝ) (hf : ∀ i, 0 ≤ f i) :
      ∑ z, w z * (|R z| * (f (x z) + f (y z))) ≤
        1 * ∑ i, (1:ℝ) * (height100 K Y i * f i) := by
    refine le_trans (sum100 K hK (fun v s t => |Y v s-Y v t| * (f s+f t))).le ?_
    refine le_trans (sum_le_sum fun v _ =>
      load100 (K v) (hK v) (hrow v) (hsym v) (Y v) f (fun s => (hY v s).1) hf) ?_
    rw [sum_comm]
    simp only [one_mul,height100,seen100,predicted100,← sum_add_distrib,sum_mul,le_refl]
  have hd : ∑ z, w z * (F (x z)-F (y z))^2 = ∑ v, edge100 (K v) F :=
    sum100 K hK (fun _ s t => (F s-F t)^2)
  have hm := PaperB.Relative.pairs (fun _ => 1) (drift100 K Y) (height100 K Y) F w R x y
    (fun _ => zero_le_one) (fun z => (half_pos z.property).le) zero_lt_one he ht hr
    (fun z => hosc _ _ _ z.property) hc hl
  rw [hd] at hm
  simpa only [one_mul] using hm

end PaperB.Redraw93
#print axioms PaperB.Redraw93.pairs100
