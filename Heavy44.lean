module
public import Mathlib

@[expose] public section

/-! # Heavy44: the large-`K` edge deduction of `Hard.md` §2

Finite deduction below (4) in `Hard.md` §2 ("For all edges with `K_j > L₀ℓ` apply
Cauchy–Schwarz ..."), for abstract fields `G` on available sites.

Setting.
* finite vertex type `ι`, neighbourhoods `N : ι → Finset ι`, bundled in `Nbhd d N`:
  symmetric, loopless, degree `≤ d`, and distinct `i, x` have at most two common neighbours;
* finite configuration type `Ω` with arbitrary nonnegative weights `μ`
  (normalisation is never used);
* per configuration, the available set `Av ω` and activities `0 ≤ lam i ≤ Λ`, giving
  `w ω i = lam i · 1[i ∈ Av ω]`; `K ω j = ∑_{x ∈ N j} w ω x`;
* `Eᵢ = μ[wᵢ Gᵢ²]`, `E = ∑ μ(ω) ∑ᵢ wᵢ Gᵢ²` (so `G` off the support is irrelevant);
* `H = ∑ᵢ ∑ₓ Hm i x` for arbitrary nonnegative `Hm` with `Hm i i = 0`.

Main results.
* `heavy_young`  : for every `c > 0`,
    `2·Jheavy ≤ c·(d ε Λ E + 2 B Λ H) + E / c`;
* `heavy_sqrt`   : `Jheavy ≤ √(E · (d ε Λ E + 2 B Λ H))`;
* `heavy_union`  : the sum over directed edges where `K_i > t` or `K_j > t` is at most
    `2 √(E · (d ε Λ E + 2 B Λ H))`;
* `multiplicity_two` : `∑_{j ∈ N i} ∑_{x ∈ N j} Hm i x ≤ 2 ∑ₓ Hm i x`.

The core is proved for an abstract nonnegative weight `w` (`*_gen`) and then specialised.
-/

set_option linter.unusedSectionVars false

open Finset

noncomputable section

namespace Heavy44

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Neighbourhood structure: symmetric, loopless, degree at most `d`, and distinct sites have
at most two common neighbours. -/
structure Nbhd (d : ℕ) (N : ι → Finset ι) : Prop where
  symm : ∀ i j, j ∈ N i ↔ i ∈ N j
  loopless : ∀ i, i ∉ N i
  deg : ∀ i, (N i).card ≤ d
  common : ∀ i x, i ≠ x → (N i ∩ N x).card ≤ 2

/-- `K ω j = ∑_{x ∈ N j} w ω x`. -/
def K (N : ι → Finset ι) (w : Ω → ι → ℝ) (ω : Ω) (j : ι) : ℝ := ∑ x ∈ N j, w ω x

/-- `Eᵢ = μ[wᵢ Gᵢ²]`. -/
def Ei (μ : Ω → ℝ) (w G : Ω → ι → ℝ) (i : ι) : ℝ := ∑ ω, μ ω * (w ω i * G ω i ^ 2)

/-- `E = ∑ μ(ω) ∑ᵢ wᵢ Gᵢ²`. -/
def Etot (μ : Ω → ℝ) (w G : Ω → ι → ℝ) : ℝ := ∑ ω, μ ω * ∑ i, w ω i * G ω i ^ 2

/-- `H = ∑ᵢ Hᵢ = ∑ᵢ ∑ₓ Hm i x`. -/
def Htot (Hm : ι → ι → ℝ) : ℝ := ∑ i, ∑ x, Hm i x

/-- Absolute interaction over directed edges `(i, j)`, `j ∈ N i`, with `K_j > t`. -/
def Jheavy (N : ι → Finset ι) (μ : Ω → ℝ) (w G : Ω → ι → ℝ) (t : ℝ) : ℝ :=
  ∑ ω, μ ω * ∑ i, ∑ j ∈ N i,
    if t < K N w ω j then w ω i * w ω j * |G ω i * G ω j| else 0

/-- Absolute interaction over directed edges with `K_i > t` or `K_j > t`. -/
def Jboth (N : ι → Finset ι) (μ : Ω → ℝ) (w G : Ω → ι → ℝ) (t : ℝ) : ℝ :=
  ∑ ω, μ ω * ∑ i, ∑ j ∈ N i,
    if t < K N w ω i ∨ t < K N w ω j then w ω i * w ω j * |G ω i * G ω j| else 0

/-- The per directed edge hypothesis, the consequence of (4):
`μ[wᵢ wⱼ 1{Kⱼ > t} Kⱼ Gᵢ²] ≤ ε Λ Eᵢ + B Λ ∑_{x ∈ N j} Hm i x`. -/
def EdgeBound (N : ι → Finset ι) (μ : Ω → ℝ) (w G : Ω → ι → ℝ) (Hm : ι → ι → ℝ)
    (t ε B Λ : ℝ) : Prop :=
  ∀ i, ∀ j ∈ N i,
    ∑ ω, μ ω * (if t < K N w ω j then w ω i * w ω j * K N w ω j * G ω i ^ 2 else 0)
      ≤ ε * Λ * Ei μ w G i + B * Λ * ∑ x ∈ N j, Hm i x

/-! ## Elementary pieces -/

lemma Etot_eq_sum_Ei (μ : Ω → ℝ) (w G : Ω → ι → ℝ) :
    Etot μ w G = ∑ i, Ei μ w G i := by
  unfold Etot Ei
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma K_nonneg {N : ι → Finset ι} {w : Ω → ι → ℝ} (hw : ∀ ω i, 0 ≤ w ω i) (ω : Ω) (j : ι) :
    0 ≤ K N w ω j :=
  Finset.sum_nonneg fun x _ => hw ω x

lemma Ei_nonneg {μ : Ω → ℝ} {w : Ω → ι → ℝ} (G : Ω → ι → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (hw : ∀ ω i, 0 ≤ w ω i) (i : ι) : 0 ≤ Ei μ w G i :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (mul_nonneg (hw ω i) (sq_nonneg _))

/-- Swapping the two indices of a directed-edge sum, by symmetry of `N`. -/
lemma sum_edges_swap {N : ι → Finset ι} (hsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (f : ι → ι → ℝ) : ∑ i, ∑ j ∈ N i, f i j = ∑ i, ∑ j ∈ N i, f j i := by
  refine Finset.sum_comm' ?_
  intro i j
  simp only [Finset.mem_univ, true_and, and_true]
  exact hsymm i j

/-- The multiplicity-two sum: for fixed `i`, every second site `x` is reached through at most
two common neighbours `j`; the diagonal `x = i` carries `Hm i i = 0`. -/
theorem multiplicity_two {d : ℕ} {N : ι → Finset ι} (hN : Nbhd d N) (Hm : ι → ι → ℝ)
    (hH : ∀ i x, 0 ≤ Hm i x) (hdiag : ∀ i, Hm i i = 0) (i : ι) :
    ∑ j ∈ N i, ∑ x ∈ N j, Hm i x ≤ 2 * ∑ x, Hm i x := by
  have h1 : ∑ j ∈ N i, ∑ x ∈ N j, Hm i x
      = ∑ x, ((N i).filter (fun j => x ∈ N j)).card * Hm i x := by
    calc ∑ j ∈ N i, ∑ x ∈ N j, Hm i x
        = ∑ j ∈ N i, ∑ x, if x ∈ N j then Hm i x else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ x, ∑ j ∈ N i, if x ∈ N j then Hm i x else 0 := Finset.sum_comm
      _ = ∑ x, ((N i).filter (fun j => x ∈ N j)).card * Hm i x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : i = x
  · subst hx; simp [hdiag]
  · have hfil : (N i).filter (fun j => x ∈ N j) = N i ∩ N x := by
      ext j; simp [Finset.mem_inter, hN.symm j x]
    have hc : (((N i).filter (fun j => x ∈ N j)).card : ℝ) ≤ 2 := by
      rw [hfil]; exact_mod_cast hN.common i x hx
    exact mul_le_mul_of_nonneg_right hc (hH i x)

/-- Pointwise Young: `2ab|gh| ≤ c·ab·k·g² + ab·h²/(c k)` for `a, b ≥ 0`, `c, k > 0`. -/
lemma young_point {a b g h c k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hk : 0 < k) :
    a * b * |g * h| ≤ c / 2 * (a * b * k * g ^ 2) + 1 / (2 * c) * (a * b * h ^ 2 / k) := by
  have hu : 0 < c * k := mul_pos hc hk
  have key : 2 * |g * h| ≤ c * k * g ^ 2 + h ^ 2 / (c * k) := by
    rw [abs_mul, ← sq_abs g, ← sq_abs h, add_div' _ _ _ hu.ne', le_div_iff₀ hu]
    nlinarith [sq_nonneg (c * k * |g| - |h|)]
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have : a * b * |g * h| ≤ a * b * ((c * k * g ^ 2 + h ^ 2 / (c * k)) / 2) := by
    apply mul_le_mul_of_nonneg_left _ hab; linarith
  calc a * b * |g * h| ≤ a * b * ((c * k * g ^ 2 + h ^ 2 / (c * k)) / 2) := this
    _ = c / 2 * (a * b * k * g ^ 2) + 1 / (2 * c) * (a * b * h ^ 2 / k) := by
      field_simp

/-- Linear comparison of directed-edge sums. -/
lemma edge_sum_le {N : ι → Finset ι} {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (T P Q : Ω → ι → ι → ℝ) (α β : ℝ)
    (h : ∀ ω i, ∀ j ∈ N i, T ω i j ≤ α * P ω i j + β * Q ω i j) :
    ∑ ω, μ ω * ∑ i, ∑ j ∈ N i, T ω i j
      ≤ α * (∑ ω, μ ω * ∑ i, ∑ j ∈ N i, P ω i j)
        + β * (∑ ω, μ ω * ∑ i, ∑ j ∈ N i, Q ω i j) := by
  calc ∑ ω, μ ω * ∑ i, ∑ j ∈ N i, T ω i j
      ≤ ∑ ω, μ ω * ∑ i, ∑ j ∈ N i, (α * P ω i j + β * Q ω i j) := by
        gcongr with ω _ i _ j hj
        · exact hμ ω
        · exact h ω i j hj
    _ = _ := by
        simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun ω _ => ?_ <;>
          refine Finset.sum_congr rfl fun i _ => ?_ <;>
          refine Finset.sum_congr rfl fun j _ => ?_ <;> ring

/-! ## The two Cauchy–Schwarz factors -/

/-- The `1/K_j` factor: summing over available `i ∈ N j` gives `K_j`, so it is at most `E`. -/
theorem second_factor_le {N : ι → Finset ι} (hsymm : ∀ i j, j ∈ N i ↔ i ∈ N j)
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {w : Ω → ι → ℝ} (hw : ∀ ω i, 0 ≤ w ω i)
    (G : Ω → ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ ω, μ ω * ∑ i, ∑ j ∈ N i,
        (if t < K N w ω j then w ω i * w ω j * G ω j ^ 2 / K N w ω j else 0)
      ≤ Etot μ w G := by
  unfold Etot
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hμ ω)
  rw [sum_edges_swap hsymm]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hK
  · have hKpos : 0 < K N w ω j := lt_of_le_of_lt ht hK
    have : ∑ i ∈ N j, w ω i * w ω j * G ω j ^ 2 / K N w ω j = w ω j * G ω j ^ 2 := by
      rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
      change K N w ω j * w ω j * G ω j ^ 2 / K N w ω j = _
      field_simp
    rw [this]
  · simp only [Finset.sum_const_zero]
    exact mul_nonneg (hw ω j) (sq_nonneg _)

/-- The `K_j` factor: by the per-edge bound, the degree bound and the multiplicity-two sum,
it is at most `d ε Λ E + 2 B Λ H`. -/
theorem first_factor_le {d : ℕ} {N : ι → Finset ι} (hN : Nbhd d N)
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {w : Ω → ι → ℝ} (hw : ∀ ω i, 0 ≤ w ω i)
    (G : Ω → ι → ℝ) (Hm : ι → ι → ℝ) (hH : ∀ i x, 0 ≤ Hm i x) (hdiag : ∀ i, Hm i i = 0)
    {t ε B Λ : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    (hedge : EdgeBound N μ w G Hm t ε B Λ) :
    ∑ ω, μ ω * ∑ i, ∑ j ∈ N i,
        (if t < K N w ω j then w ω i * w ω j * K N w ω j * G ω i ^ 2 else 0)
      ≤ d * ε * Λ * Etot μ w G + 2 * B * Λ * Htot Hm := by
  have hswap : ∑ ω, μ ω * ∑ i, ∑ j ∈ N i,
        (if t < K N w ω j then w ω i * w ω j * K N w ω j * G ω i ^ 2 else 0)
      = ∑ i, ∑ j ∈ N i, ∑ ω,
        μ ω * (if t < K N w ω j then w ω i * w ω j * K N w ω j * G ω i ^ 2 else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hswap, Etot_eq_sum_Ei, Htot, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑ j ∈ N i, ∑ ω,
        μ ω * (if t < K N w ω j then w ω i * w ω j * K N w ω j * G ω i ^ 2 else 0)
      ≤ ∑ j ∈ N i, (ε * Λ * Ei μ w G i + B * Λ * ∑ x ∈ N j, Hm i x) :=
        Finset.sum_le_sum fun j hj => hedge i j hj
    _ = (N i).card * (ε * Λ * Ei μ w G i) + B * Λ * ∑ j ∈ N i, ∑ x ∈ N j, Hm i x := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ d * (ε * Λ * Ei μ w G i) + B * Λ * (2 * ∑ x, Hm i x) := by
        have hEi : 0 ≤ ε * Λ * Ei μ w G i :=
          mul_nonneg (mul_nonneg hε hΛ) (Ei_nonneg G hμ hw i)
        have hd : ((N i).card : ℝ) ≤ d := by exact_mod_cast hN.deg i
        exact add_le_add (mul_le_mul_of_nonneg_right hd hEi)
          (mul_le_mul_of_nonneg_left (multiplicity_two hN Hm hH hdiag i) (mul_nonneg hB hΛ))
    _ = d * ε * Λ * Ei μ w G i + 2 * B * Λ * ∑ x, Hm i x := by ring

/-! ## Young with any parameter, and the square-root form -/

/-- Young form, any `c > 0`, abstract nonnegative weights. -/
theorem heavy_young_gen {d : ℕ} {N : ι → Finset ι} (hN : Nbhd d N)
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {w : Ω → ι → ℝ} (hw : ∀ ω i, 0 ≤ w ω i)
    (G : Ω → ι → ℝ) (Hm : ι → ι → ℝ) (hH : ∀ i x, 0 ≤ Hm i x) (hdiag : ∀ i, Hm i i = 0)
    {t ε B Λ : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    (hedge : EdgeBound N μ w G Hm t ε B Λ) {c : ℝ} (hc : 0 < c) :
    2 * Jheavy N μ w G t
      ≤ c * (d * ε * Λ * Etot μ w G + 2 * B * Λ * Htot Hm) + Etot μ w G / c := by
  have hpt := edge_sum_le (N := N) hμ
    (fun ω i j => if t < K N w ω j then w ω i * w ω j * |G ω i * G ω j| else 0)
    (fun ω i j => if t < K N w ω j then w ω i * w ω j * K N w ω j * G ω i ^ 2 else 0)
    (fun ω i j => if t < K N w ω j then w ω i * w ω j * G ω j ^ 2 / K N w ω j else 0)
    (c / 2) (1 / (2 * c)) (by
      intro ω i j _
      split_ifs with hK
      · exact young_point (hw ω i) (hw ω j) hc (lt_of_le_of_lt ht hK)
      · simp)
  have h1 := first_factor_le hN hμ hw G Hm hH hdiag hε hB hΛ hedge
  have h2 := second_factor_le hN.symm hμ hw G ht
  have hc2 : 0 ≤ c / 2 := by positivity
  have hc3 : 0 ≤ 1 / (2 * c) := by positivity
  unfold Jheavy
  have := le_trans hpt (add_le_add (mul_le_mul_of_nonneg_left h1 hc2)
    (mul_le_mul_of_nonneg_left h2 hc3))
  have e : 2 * (c / 2 * (d * ε * Λ * Etot μ w G + 2 * B * Λ * Htot Hm)
      + 1 / (2 * c) * Etot μ w G)
      = c * (d * ε * Λ * Etot μ w G + 2 * B * Λ * Htot Hm) + Etot μ w G / c := by
    field_simp
  linarith

/-- Optimising Young over the parameter. -/
lemma le_sqrt_of_forall_young {J E X : ℝ} (hE : 0 ≤ E) (hX : 0 ≤ X)
    (h : ∀ c : ℝ, 0 < c → 2 * J ≤ c * X + E / c) : J ≤ √(E * X) := by
  rcases hX.eq_or_lt with hX0 | hXpos
  · -- `X = 0`: `2J ≤ E / c` for every `c`, so `J ≤ 0`
    subst hX0
    simp only [mul_zero, Real.sqrt_zero]
    by_contra hJ
    have hJ := not_le.mp hJ
    have hc : 0 < (E + 1) / J := by positivity
    have := h _ hc
    rw [mul_zero, zero_add, div_div_eq_mul_div, le_div_iff₀ (by linarith)] at this
    nlinarith
  rcases hE.eq_or_lt with hE0 | hEpos
  · -- `E = 0`: `2J ≤ c X` for every `c`, so `J ≤ 0`
    subst hE0
    simp only [zero_mul, Real.sqrt_zero]
    by_contra hJ
    have hJ := not_le.mp hJ
    have hc : 0 < J / X := by positivity
    have := h _ hc
    rw [zero_div, add_zero, div_mul_cancel₀ _ hXpos.ne'] at this
    linarith
  · -- `c = √E / √X`
    have hsE := Real.sqrt_pos.mpr hEpos
    have hsX := Real.sqrt_pos.mpr hXpos
    have := h (√E / √X) (div_pos hsE hsX)
    have hE' : E = √E * √E := (Real.mul_self_sqrt hE).symm
    have hX' : X = √X * √X := (Real.mul_self_sqrt hX).symm
    have e1 : √E / √X * X = √E * √X := by
      rw [div_mul_eq_mul_div, div_eq_iff hsX.ne']
      linear_combination √E * hX'
    have e2 : E / (√E / √X) = √E * √X := by
      rw [div_div_eq_mul_div, div_eq_iff hsE.ne']
      linear_combination √X * hE'
    rw [e1, e2] at this
    rw [Real.sqrt_mul hE]
    linarith

/-- Square-root form, abstract nonnegative weights. -/
theorem heavy_sqrt_gen {d : ℕ} {N : ι → Finset ι} (hN : Nbhd d N)
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {w : Ω → ι → ℝ} (hw : ∀ ω i, 0 ≤ w ω i)
    (G : Ω → ι → ℝ) (Hm : ι → ι → ℝ) (hH : ∀ i x, 0 ≤ Hm i x) (hdiag : ∀ i, Hm i i = 0)
    {t ε B Λ : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    (hedge : EdgeBound N μ w G Hm t ε B Λ) :
    Jheavy N μ w G t ≤ √(Etot μ w G * (d * ε * Λ * Etot μ w G + 2 * B * Λ * Htot Hm)) := by
  have hE : 0 ≤ Etot μ w G := by
    rw [Etot_eq_sum_Ei]; exact Finset.sum_nonneg fun i _ => Ei_nonneg G hμ hw i
  have hHt : 0 ≤ Htot Hm := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => hH i x
  refine le_sqrt_of_forall_young hE (by positivity) fun c hc => ?_
  exact heavy_young_gen hN hμ hw G Hm hH hdiag ht hε hB hΛ hedge hc

/-- Union of both orders: edges with `K_i > t` or `K_j > t` cost at most twice the bound. -/
theorem heavy_union_gen {d : ℕ} {N : ι → Finset ι} (hN : Nbhd d N)
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {w : Ω → ι → ℝ} (hw : ∀ ω i, 0 ≤ w ω i)
    (G : Ω → ι → ℝ) (Hm : ι → ι → ℝ) (hH : ∀ i x, 0 ≤ Hm i x) (hdiag : ∀ i, Hm i i = 0)
    {t ε B Λ : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    (hedge : EdgeBound N μ w G Hm t ε B Λ) :
    Jboth N μ w G t
      ≤ 2 * √(Etot μ w G * (d * ε * Λ * Etot μ w G + 2 * B * Λ * Htot Hm)) := by
  have hJ := heavy_sqrt_gen hN hμ hw G Hm hH hdiag ht hε hB hΛ hedge
  -- the `K_i > t` part is `Jheavy` with the roles of `i, j` exchanged
  have hrev : ∑ ω, μ ω * ∑ i, ∑ j ∈ N i,
      (if t < K N w ω i then w ω i * w ω j * |G ω i * G ω j| else 0) = Jheavy N μ w G t := by
    unfold Jheavy
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [sum_edges_swap hN.symm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_comm (w ω j), mul_comm (G ω j)]
  have hle := edge_sum_le (N := N) hμ
    (fun ω i j => if t < K N w ω i ∨ t < K N w ω j then
      w ω i * w ω j * |G ω i * G ω j| else 0)
    (fun ω i j => if t < K N w ω j then w ω i * w ω j * |G ω i * G ω j| else 0)
    (fun ω i j => if t < K N w ω i then w ω i * w ω j * |G ω i * G ω j| else 0)
    1 1 (by
      intro ω i j _
      have hp : 0 ≤ w ω i * w ω j * |G ω i * G ω j| :=
        mul_nonneg (mul_nonneg (hw ω i) (hw ω j)) (abs_nonneg _)
      split_ifs <;> simp_all)
  unfold Jboth
  rw [hrev] at hle
  change _ ≤ 1 * Jheavy N μ w G t + 1 * Jheavy N μ w G t at hle
  linarith

/-! ## Specialisation to `w_i = λ_i 1_{V_i}` -/

/-- `w ω i = lam i · 1[i ∈ Av ω]`. -/
def wt (lam : ι → ℝ) (Av : Ω → Finset ι) (ω : Ω) (i : ι) : ℝ :=
  if i ∈ Av ω then lam i else 0

lemma wt_nonneg {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) (Av : Ω → Finset ι) (ω : Ω) (i : ι) :
    0 ≤ wt lam Av ω i := by
  unfold wt; split_ifs <;> simp [hlam i]

lemma wt_le {lam : ι → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hlam : ∀ i, lam i ≤ Λ)
    (Av : Ω → Finset ι) (ω : Ω) (i : ι) : wt lam Av ω i ≤ Λ := by
  unfold wt; split_ifs <;> simp [hlam i, hΛ]

/-- **Main theorem** (`Hard.md` §2, edges with `K_j > t`). -/
theorem heavy_sqrt {d : ℕ} {N : ι → Finset ι} (hN : Nbhd d N)
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (Av : Ω → Finset ι) (G : Ω → ι → ℝ)
    (Hm : ι → ι → ℝ) (hH : ∀ i x, 0 ≤ Hm i x) (hdiag : ∀ i, Hm i i = 0)
    {t ε B Λ : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    (hedge : EdgeBound N μ (wt lam Av) G Hm t ε B Λ) :
    Jheavy N μ (wt lam Av) G t
      ≤ √(Etot μ (wt lam Av) G
          * (d * ε * Λ * Etot μ (wt lam Av) G + 2 * B * Λ * Htot Hm)) :=
  heavy_sqrt_gen hN hμ (wt_nonneg hlam Av) G Hm hH hdiag ht hε hB hΛ hedge

/-- Young form with any parameter `c > 0`. -/
theorem heavy_young {d : ℕ} {N : ι → Finset ι} (hN : Nbhd d N)
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (Av : Ω → Finset ι) (G : Ω → ι → ℝ)
    (Hm : ι → ι → ℝ) (hH : ∀ i x, 0 ≤ Hm i x) (hdiag : ∀ i, Hm i i = 0)
    {t ε B Λ : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    (hedge : EdgeBound N μ (wt lam Av) G Hm t ε B Λ) {c : ℝ} (hc : 0 < c) :
    2 * Jheavy N μ (wt lam Av) G t
      ≤ c * (d * ε * Λ * Etot μ (wt lam Av) G + 2 * B * Λ * Htot Hm)
        + Etot μ (wt lam Av) G / c :=
  heavy_young_gen hN hμ (wt_nonneg hlam Av) G Hm hH hdiag ht hε hB hΛ hedge hc

/-- **Union corollary**: directed edges with `K_i > t` or `K_j > t`. -/
theorem heavy_union {d : ℕ} {N : ι → Finset ι} (hN : Nbhd d N)
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (Av : Ω → Finset ι) (G : Ω → ι → ℝ)
    (Hm : ι → ι → ℝ) (hH : ∀ i x, 0 ≤ Hm i x) (hdiag : ∀ i, Hm i i = 0)
    {t ε B Λ : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    (hedge : EdgeBound N μ (wt lam Av) G Hm t ε B Λ) :
    Jboth N μ (wt lam Av) G t
      ≤ 2 * √(Etot μ (wt lam Av) G
          * (d * ε * Λ * Etot μ (wt lam Av) G + 2 * B * Λ * Htot Hm)) :=
  heavy_union_gen hN hμ (wt_nonneg hlam Av) G Hm hH hdiag ht hε hB hΛ hedge

end Heavy44

end

#print axioms Heavy44.multiplicity_two
#print axioms Heavy44.heavy_young
#print axioms Heavy44.heavy_sqrt
#print axioms Heavy44.heavy_union
