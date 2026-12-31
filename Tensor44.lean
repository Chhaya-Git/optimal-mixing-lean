module
public import Mathlib
public import Vacancy44

@[expose] public section

/-!
# Tensor44: the product-space value bound of HardNew.md §2 (after (4))

`q_* (f(0) - μ f)^2 ≤ 4/(1+K) Σ_i μ[Var_i f]`.

Part 1 (abstract): a finite weighted space `Ω` with weights `m ≥ 0`, the bilinear form
`ip m f g = Σ_x m x f x g x`, and a family `G S` (`S : Finset ι`) with
`ip m (G S) (G T) = [S = T] Π_{i∈S} k i`. If `f(0) - mean = Σ_{S≠∅} ip m f (G S)` and for each
`i` the residual `r i` has the same coefficients as `f` on `{G S | i ∈ S}`, then the bound
holds with `ip m (r i) (r i)` on the right. Proof: Bessel per `i` plus
`Vacancy44.cauchy_combination`.

Part 2 (product): `Ω = ∀ i, X i`, `m x = Π_i p i (x i)`, `p i (e i) = (1 + k i)⁻¹`,
`ψ i = k i` at `e i` and `-1` elsewhere, `G S x = Π_{i∈S} ψ i (x i)`, `r i = f - E_i f`.
All hypotheses of Part 1 are derived, and `μ[(f - E_i f)^2] = μ[Var_i f]`.
-/

open Finset

namespace Tensor44

section Abstract

variable {Ω : Type*} [Fintype Ω]

/-- The weighted bilinear form `Σ_x m x f x g x`. -/
def ip (m : Ω → ℝ) (f g : Ω → ℝ) : ℝ := ∑ x, m x * f x * g x

lemma ip_self_nonneg {m : Ω → ℝ} (hm : ∀ x, 0 ≤ m x) (f : Ω → ℝ) : 0 ≤ ip m f f :=
  sum_nonneg fun x _ => by rw [mul_assoc]; exact mul_nonneg (hm x) (mul_self_nonneg _)

/-- A null vector is orthogonal to everything. -/
lemma ip_eq_zero_of_self {m : Ω → ℝ} (hm : ∀ x, 0 ≤ m x) {g : Ω → ℝ} (hg : ip m g g = 0)
    (f : Ω → ℝ) : ip m f g = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg fun x (_ : x ∈ univ) => by
    rw [mul_assoc]; exact mul_nonneg (hm x) (mul_self_nonneg (g x))).1 hg
  refine sum_eq_zero fun x _ => ?_
  have hx := h x (mem_univ x)
  rcases mul_eq_zero.1 hx with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2 <;> simp [h2]
  · simp [h1]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- **Bessel.** For an orthogonal family with `ip (G S) (G S) = w S`, and any subfamily `F`,
`Σ_{S∈F} ip(r, G S)^2 / w S ≤ ip(r, r)`. -/
lemma bessel {m : Ω → ℝ} (hm : ∀ x, 0 ≤ m x) (G : Finset ι → Ω → ℝ) (w : Finset ι → ℝ)
    (horth : ∀ S T, ip m (G S) (G T) = if S = T then w S else 0)
    (F : Finset (Finset ι)) (r : Ω → ℝ) :
    ∑ S ∈ F, ip m r (G S) ^ 2 / w S ≤ ip m r r := by
  set c : Finset ι → ℝ := fun S => ip m r (G S) with hc
  set a : Finset ι → ℝ := fun S => c S / w S with ha
  set u : Ω → ℝ := fun x => ∑ S ∈ F, a S * G S x with hu
  have hpos := ip_self_nonneg hm (fun x => r x - u x)
  have hexp : ip m (fun x => r x - u x) (fun x => r x - u x)
      = ip m r r - 2 * ip m r u + ip m u u := by
    simp only [ip, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    ring
  have hru : ip m r u = ∑ S ∈ F, a S * c S := by
    simp only [ip, hu, hc, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => sum_congr rfl fun x _ => ?_
    ring
  have huu : ip m u u = ∑ S ∈ F, a S * a S * w S := by
    have h1 : ip m u u = ∑ S ∈ F, ∑ T ∈ F, a S * a T * ip m (G S) (G T) := by
      simp only [ip, hu, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun T _ => sum_congr rfl fun x _ => ?_
      ring
    rw [h1]
    refine sum_congr rfl fun S hS => ?_
    simp only [horth, mul_ite, mul_zero]
    rw [sum_ite_eq F S]
    simp [hS]
  have hterm : ∀ S, a S * c S = c S ^ 2 / w S := fun S => by
    simp only [ha]; ring
  have hterm2 : ∀ S, a S * a S * w S = c S ^ 2 / w S := fun S => by
    simp only [ha]
    by_cases hw : w S = 0
    · simp [hw]
    · field_simp
  rw [hexp, hru, huu] at hpos
  simp only [hterm, hterm2] at hpos
  show ∑ S ∈ F, c S ^ 2 / w S ≤ ip m r r
  linarith

/-- **Abstract value bound.** -/
theorem abstract_bound {m : Ω → ℝ} (hm : ∀ x, 0 ≤ m x)
    (k : ι → ℝ) (hk0 : ∀ i, 0 ≤ k i) (hk1 : ∀ i, k i ≤ 1)
    (G : Finset ι → Ω → ℝ)
    (horth : ∀ S T, ip m (G S) (G T) = if S = T then ∏ i ∈ S, k i else 0)
    (f : Ω → ℝ) (r : ι → Ω → ℝ)
    (hr : ∀ i S, i ∈ S → ip m (r i) (G S) = ip m f (G S)) :
    (∏ i, (1 + k i)⁻¹) * (∑ S ∈ univ.filter (fun S : Finset ι => S.Nonempty), ip m f (G S)) ^ 2
      ≤ 4 / (1 + ∑ i, k i) * ∑ i, ip m (r i) (r i) := by
  set w : Finset ι → ℝ := fun S => ∏ i ∈ S, k i with hw
  have hw0 : ∀ S, 0 ≤ w S := fun S => prod_nonneg fun i _ => hk0 i
  set v : Finset ι → ℝ := fun S => ip m f (G S) ^ 2 / w S with hv
  have hv0 : ∀ S, 0 ≤ v S := fun S => div_nonneg (sq_nonneg _) (hw0 S)
  have hx : ∀ S : Finset ι, S.Nonempty → ‖ip m f (G S)‖ ^ 2 ≤ v S * ∏ i ∈ S, k i := by
    intro S _
    rw [Real.norm_eq_abs, sq_abs]
    by_cases h0 : w S = 0
    · have hself : ip m (G S) (G S) = 0 := by rw [horth]; simpa using h0
      rw [ip_eq_zero_of_self hm hself f]
      rw [zero_pow two_ne_zero]
      exact mul_nonneg (hv0 S) (hw0 S)
    · show _ ≤ ip m f (G S) ^ 2 / w S * w S
      rw [div_mul_cancel₀ _ h0]
  have hcc := Vacancy44.cauchy_combination k hk0 hk1 (fun S => ip m f (G S)) v hv0 hx
  rw [Real.norm_eq_abs, sq_abs] at hcc
  refine hcc.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num)
    (by linarith [sum_nonneg fun i (_ : i ∈ univ) => hk0 i])))
  calc ∑ S : Finset ι, (S.card : ℝ) * v S
      = ∑ S : Finset ι, ∑ i ∈ S, v S := by simp [sum_const, nsmul_eq_mul]
    _ = ∑ i, ∑ S ∈ univ.filter (fun S : Finset ι => i ∈ S), v S := by
        apply sum_comm'
        intro S i
        simp
    _ ≤ ∑ i, ip m (r i) (r i) := by
        refine sum_le_sum fun i _ => ?_
        have hb := bessel hm G w (fun S T => horth S T)
          (univ.filter (fun S : Finset ι => i ∈ S)) (r i)
        refine le_of_eq_of_le (sum_congr rfl fun S hS => ?_) hb
        simp only [mem_filter, mem_univ, true_and] at hS
        simp only [hv, hr i S hS]

end Abstract

section Product

open Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Product weight `Π_i p i (x i)`. -/
def m (p : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ := ∏ i, p i (x i)

/-- Expectation under the product weight. -/
def mean (p : ∀ i, X i → ℝ) (f : (∀ i, X i) → ℝ) : ℝ := ∑ x, m p x * f x

/-- `E_i f`: integrate out coordinate `i`. -/
def condExp (p : ∀ i, X i → ℝ) (i : ι) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  ∑ s, p i s * f (update x i s)

/-- `Var_i f`: conditional variance in coordinate `i`. -/
def condVar (p : ∀ i, X i → ℝ) (i : ι) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  ∑ s, p i s * (f (update x i s) - condExp p i f x) ^ 2

/-- `ψ_i = (1 + k_i) 1_{e_i} - 1`, i.e. `k_i` at the empty point and `-1` elsewhere. -/
def ψ (e : ∀ i, X i) (k : ι → ℝ) (i : ι) (s : X i) : ℝ := if s = e i then k i else -1

/-- `G_S x = Π_{i∈S} ψ_i (x i)`. -/
def G (e : ∀ i, X i) (k : ι → ℝ) (S : Finset ι) (x : ∀ i, X i) : ℝ := ∏ i ∈ S, ψ e k i (x i)

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
lemma m_update (p : ∀ i, X i → ℝ) (x : ∀ i, X i) (i : ι) (s : X i) :
    m p (update x i s) * p i (x i) = m p x * p i s := by
  have h : ∀ t : X i, m p (update x i t) = p i t * ∏ j ∈ univ \ {i}, p j (x j) := by
    intro t
    simp only [m]
    rw [show (fun j => p j (update x i t j)) = update (fun j => p j (x j)) i (p i t) from
      funext fun j => apply_update p x i t j]
    exact prod_update_of_mem (mem_univ i) _ _
  have hx := h (x i)
  rw [update_eq_self] at hx
  rw [h s, hx]
  ring

omit [∀ i, DecidableEq (X i)] in
/-- Tower property `μ F = μ (E_i F)`. -/
lemma mean_condExp {p : ∀ i, X i → ℝ} (hp1 : ∀ i, ∑ s, p i s = 1) (i : ι)
    (F : (∀ i, X i) → ℝ) : mean p (condExp p i F) = mean p F := by
  let σ : (∀ j, X j) × X i → (∀ j, X j) × X i := fun z => (update z.1 i z.2, z.1 i)
  have hσ : Involutive σ := by
    intro z
    simp [σ]
  calc mean p (condExp p i F)
      = ∑ x, ∑ s, m p (update x i s) * p i (x i) * F (update x i s) := by
        simp only [mean, condExp, mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun s _ => ?_
        rw [m_update]
        ring
    _ = ∑ z : (∀ j, X j) × X i, m p (update z.1 i z.2) * p i (z.1 i) * F (update z.1 i z.2) :=
        (Fintype.sum_prod_type' (fun x s => m p (update x i s) * p i (x i) * F (update x i s))).symm
    _ = ∑ z : (∀ j, X j) × X i, p i z.2 * (m p z.1 * F z.1) := by
        apply Fintype.sum_equiv (hσ.toPerm σ)
        intro z
        simp only [Involutive.coe_toPerm, σ]
        ring
    _ = ∑ y, ∑ t, p i t * (m p y * F y) :=
        Fintype.sum_prod_type' (fun y t => p i t * (m p y * F y))
    _ = mean p F := by
        simp only [mean, ← sum_mul, hp1, one_mul]

omit [Fintype ι] [∀ i, DecidableEq (X i)] in
lemma condExp_update (p : ∀ i, X i → ℝ) (i : ι) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i)
    (t : X i) : condExp p i f (update x i t) = condExp p i f x := by
  simp [condExp, update_idem]

omit [Fintype ι] [∀ i, DecidableEq (X i)] in
/-- `E_i ((E_i f) g) = (E_i f) (E_i g)`. -/
lemma condExp_mul_left (p : ∀ i, X i → ℝ) (i : ι) (f g : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    condExp p i (fun y => condExp p i f y * g y) x = condExp p i f x * condExp p i g x := by
  show ∑ s, p i s * (condExp p i f (update x i s) * g (update x i s))
    = condExp p i f x * ∑ s, p i s * g (update x i s)
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [condExp_update]
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma sum_p_ψ {p : ∀ i, X i → ℝ} (hp1 : ∀ i, ∑ s, p i s = 1) {e : ∀ i, X i} {k : ι → ℝ}
    (hk0 : ∀ i, 0 ≤ k i) (he : ∀ i, p i (e i) = (1 + k i)⁻¹) (i : ι) :
    ∑ s, p i s * ψ e k i s = 0 := by
  have h : ∀ s, p i s * ψ e k i s = (if s = e i then p i (e i) * (k i + 1) else 0) - p i s := by
    intro s
    unfold ψ
    split_ifs with h
    · subst h; ring
    · ring
  have hk : (1 + k i) ≠ 0 := by linarith [hk0 i]
  simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, hp1, he]
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
lemma sum_p_ψ_sq {p : ∀ i, X i → ℝ} (hp1 : ∀ i, ∑ s, p i s = 1) {e : ∀ i, X i} {k : ι → ℝ}
    (hk0 : ∀ i, 0 ≤ k i) (he : ∀ i, p i (e i) = (1 + k i)⁻¹) (i : ι) :
    ∑ s, p i s * ψ e k i s * ψ e k i s = k i := by
  have h : ∀ s, p i s * ψ e k i s * ψ e k i s
      = (if s = e i then p i (e i) * (k i ^ 2 - 1) else 0) + p i s := by
    intro s
    unfold ψ
    split_ifs with h
    · subst h; ring
    · ring
  have hk : (1 + k i) ≠ 0 := by linarith [hk0 i]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hp1, he]
  field_simp
  ring

omit [Fintype ι] in
/-- `E_i G_S = 0` for `i ∈ S`. -/
lemma condExp_G {p : ∀ i, X i → ℝ} (hp1 : ∀ i, ∑ s, p i s = 1) {e : ∀ i, X i} {k : ι → ℝ}
    (hk0 : ∀ i, 0 ≤ k i) (he : ∀ i, p i (e i) = (1 + k i)⁻¹) {i : ι} {S : Finset ι}
    (hi : i ∈ S) (x : ∀ i, X i) : condExp p i (G e k S) x = 0 := by
  have h : ∀ s, G e k S (update x i s) = ψ e k i s * ∏ j ∈ S.erase i, ψ e k j (x j) := by
    intro s
    simp only [G]
    rw [← mul_prod_erase S _ hi, update_self]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [update_of_ne (ne_of_mem_erase hj)]
  simp only [condExp, h, ← mul_assoc, ← sum_mul, sum_p_ψ hp1 hk0 he i, zero_mul]

/-- Orthogonality: `μ(G_S G_T) = [S = T] Π_{i∈S} k i`. -/
lemma ip_G {p : ∀ i, X i → ℝ} (hp1 : ∀ i, ∑ s, p i s = 1) {e : ∀ i, X i} {k : ι → ℝ}
    (hk0 : ∀ i, 0 ≤ k i) (he : ∀ i, p i (e i) = (1 + k i)⁻¹) (S T : Finset ι) :
    ip (m p) (G e k S) (G e k T) = if S = T then ∏ i ∈ S, k i else 0 := by
  have hG : ∀ (U : Finset ι) x, G e k U x = ∏ i, if i ∈ U then ψ e k i (x i) else 1 := by
    intro U x
    rw [prod_ite_mem, univ_inter]
    rfl
  set c : ι → ℝ := fun i =>
    if i ∈ S then (if i ∈ T then k i else 0) else (if i ∈ T then 0 else 1) with hc
  have hci : ∀ i, ∑ s, p i s * ((if i ∈ S then ψ e k i s else 1) *
      (if i ∈ T then ψ e k i s else 1)) = c i := by
    intro i
    simp only [hc]
    split_ifs
    · rw [← sum_p_ψ_sq hp1 hk0 he i]
      exact sum_congr rfl fun s _ => by ring
    · simpa using sum_p_ψ hp1 hk0 he i
    · simpa using sum_p_ψ hp1 hk0 he i
    · simpa using hp1 i
  have hip : ip (m p) (G e k S) (G e k T) = ∏ i, c i := by
    simp only [ip, m, hG, ← hci]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
  rw [hip]
  split_ifs with hST
  · subst hST
    rw [show ∏ i ∈ S, k i = ∏ i, if i ∈ S then k i else 1 by rw [prod_ite_mem, univ_inter]]
    refine prod_congr rfl fun i _ => ?_
    simp only [hc]
    split_ifs <;> rfl
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra h
      push Not at h
      exact hST (Finset.ext h)
    refine prod_eq_zero (mem_univ i) ?_
    simp only [hc]
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp_all

/-- Expansion of the value at the empty state: `f(e) = Σ_S μ(f G_S)`. -/
lemma sum_ip_G {p : ∀ i, X i → ℝ} {e : ∀ i, X i} {k : ι → ℝ}
    (hk0 : ∀ i, 0 ≤ k i) (he : ∀ i, p i (e i) = (1 + k i)⁻¹) (f : (∀ i, X i) → ℝ) :
    ∑ S : Finset ι, ip (m p) f (G e k S) = f e := by
  have hsum : ∀ x, ∑ S : Finset ι, G e k S x = ∏ i, (1 + ψ e k i (x i)) :=
    fun x => Vacancy44.sum_w (fun i => ψ e k i (x i))
  calc ∑ S : Finset ι, ip (m p) f (G e k S)
      = ∑ x, m p x * f x * ∏ i, (1 + ψ e k i (x i)) := by
        simp only [ip, ← hsum, mul_sum]
        exact sum_comm
    _ = m p e * f e * ∏ i, (1 + ψ e k i (e i)) := by
        refine sum_eq_single e (fun x _ hx => ?_) (fun h => absurd (mem_univ e) h)
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ e i := by
          by_contra h
          push Not at h
          exact hx (funext h)
        rw [prod_eq_zero (mem_univ i) (by simp [ψ, hi]), mul_zero]
    _ = f e := by
        have h1 : m p e * ∏ i, (1 + ψ e k i (e i)) = 1 := by
          simp only [m, ← prod_mul_distrib]
          refine prod_eq_one fun i _ => ?_
          have hk : (1 + k i) ≠ 0 := by linarith [hk0 i]
          rw [show ψ e k i (e i) = k i by simp [ψ], he]
          field_simp
        calc m p e * f e * ∏ i, (1 + ψ e k i (e i))
            = f e * (m p e * ∏ i, (1 + ψ e k i (e i))) := by ring
          _ = f e := by rw [h1, mul_one]

/-- The residual `f - E_i f` has the same coefficients as `f` on `G_S`, `i ∈ S`. -/
lemma ip_residual_G {p : ∀ i, X i → ℝ} (hp1 : ∀ i, ∑ s, p i s = 1) {e : ∀ i, X i}
    {k : ι → ℝ} (hk0 : ∀ i, 0 ≤ k i) (he : ∀ i, p i (e i) = (1 + k i)⁻¹)
    (f : (∀ i, X i) → ℝ) {i : ι} {S : Finset ι} (hi : i ∈ S) :
    ip (m p) (fun x => f x - condExp p i f x) (G e k S) = ip (m p) f (G e k S) := by
  have h0 : mean p (fun x => condExp p i f x * G e k S x) = 0 := by
    rw [← mean_condExp hp1 i]
    have : condExp p i (fun x => condExp p i f x * G e k S x) = fun _ => 0 := by
      funext x
      rw [condExp_mul_left, condExp_G hp1 hk0 he hi x, mul_zero]
    rw [this]
    simp [mean]
  have h1 : ip (m p) (fun x => f x - condExp p i f x) (G e k S)
      = ip (m p) f (G e k S) - mean p (fun x => condExp p i f x * G e k S x) := by
    simp only [ip, mean, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    ring
  rw [h1, h0, sub_zero]

omit [∀ i, DecidableEq (X i)] in
/-- `μ[(f - E_i f)^2] = μ[Var_i f]`. -/
lemma ip_residual_self {p : ∀ i, X i → ℝ} (hp1 : ∀ i, ∑ s, p i s = 1)
    (f : (∀ i, X i) → ℝ) (i : ι) :
    ip (m p) (fun x => f x - condExp p i f x) (fun x => f x - condExp p i f x)
      = mean p (condVar p i f) := by
  have h : ip (m p) (fun x => f x - condExp p i f x) (fun x => f x - condExp p i f x)
      = mean p (fun x => (f x - condExp p i f x) ^ 2) := by
    simp only [ip, mean]
    refine sum_congr rfl fun x _ => ?_
    ring
  rw [h, ← mean_condExp hp1 i]
  congr 1
  funext x
  show ∑ s, p i s * (f (update x i s) - condExp p i f (update x i s)) ^ 2 = _
  simp only [condExp_update, condVar]

/-- **Product value bound** (HardNew.md §2, after (4)). On `Π_i X i` with product weights
`p i`, empty points `e i` with `p i (e i) = (1 + k i)⁻¹`, `0 ≤ k i ≤ 1`, `K = Σ k i`:
`q_* (f(e) - μ f)^2 ≤ 4/(1+K) Σ_i μ[Var_i f]`. -/
theorem product_bound {p : ∀ i, X i → ℝ} (hp0 : ∀ i s, 0 ≤ p i s)
    (hp1 : ∀ i, ∑ s, p i s = 1) (e : ∀ i, X i) (k : ι → ℝ)
    (hk0 : ∀ i, 0 ≤ k i) (hk1 : ∀ i, k i ≤ 1) (he : ∀ i, p i (e i) = (1 + k i)⁻¹)
    (f : (∀ i, X i) → ℝ) :
    (∏ i, (1 + k i)⁻¹) * (f e - mean p f) ^ 2
      ≤ 4 / (1 + ∑ i, k i) * ∑ i, mean p (condVar p i f) := by
  have hm : ∀ x, 0 ≤ m p x := fun x => prod_nonneg fun i _ => hp0 i (x i)
  have hab := abstract_bound hm k hk0 hk1 (G e k) (ip_G hp1 hk0 he) f
    (fun i x => f x - condExp p i f x) (fun i S hi => ip_residual_G hp1 hk0 he f hi)
  simp only [ip_residual_self hp1] at hab
  have hdec : ∑ S ∈ univ.filter (fun S : Finset ι => S.Nonempty), ip (m p) f (G e k S)
      = f e - mean p f := by
    have hsplit := sum_filter_add_sum_filter_not univ (fun S : Finset ι => S.Nonempty)
      (fun S => ip (m p) f (G e k S))
    have hempty : univ.filter (fun S : Finset ι => ¬S.Nonempty) = {∅} := by
      ext S
      simp [not_nonempty_iff_eq_empty]
    have hG0 : ip (m p) f (G e k ∅) = mean p f := by
      simp [ip, mean, G]
    rw [hempty, sum_singleton, hG0, sum_ip_G hk0 he f] at hsplit
    linarith
  rwa [hdec] at hab

end Product

end Tensor44

#print axioms Tensor44.abstract_bound
#print axioms Tensor44.product_bound
