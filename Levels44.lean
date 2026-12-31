module
public import Rare44

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Levels44: the pointwise deterministic recursion of `Levels.tex`

Ordinary case (`F = 1`).  Everything here is pointwise in a state `ω : Ω`; the state never
enters the coefficients, which are built from the retained-children map `C` alone.

* `Levels`              : directions `D` (pairs `(g,p)`, or `(z,∅)` at a centre) with retained
                          children `C`, tests `R ω s`, level sets `T ω s` (as predicates of the
                          direction's vertex), threshold `D_* > 0`, the base `g ∉ T_1 ⇒ R_1`
                          and `g ∉ T_s ⇒ #{j ∈ C(g,p) : j ∈ T_{s-1}} ≤ D_*`.
* `Levels.E`, `Levels.B` : `E_s` and `B_s` exactly as in `Levels.tex`.
* `Levels.recursion`    : `B_s ≤ 1_{E_s} + D_*⁻¹ ∑_{j ∈ C} B_{s-1}(j)` for `s ≥ 2`.
* `walks`               : number of walks of length `k` in the children graph (state-free).
* `Levels.unfold`       : `B_{m+1}(u) ≤ ∑_{k<m} D_*^{-k} ∑_w walks_k(u,w) 1_{E_{m+1-k}(w)}`.
* `Levels.terminal`     : `(eq:terminal)` with general window `j_* = m+1`;
                          `Levels.terminal5` for `j_* = 5`.
* `walks_total`, `Levels.terminal_coef` : branching `≤ d` gives coefficient sum
                          `≤ ∑_{k<m} (d/D_*)^k`.
* `Levels.centre`       : `(eq:centre)`: `1_{P_0} ≤ 1_{A_z} + (2/D_0) ∑_{u ∈ C z} (walk terms)`,
                          with coefficient sum `≤ 1 + (2d/D_0) ∑_{k<m} (d/D_*)^k`.
* `Levels.termCoef/termEv`, `Levels.centreCoef/centreEv` : the same as finite families indexed
                          by `Option (Fin m × D)`, plugged into `Rare44.majorised_rare` and
                          `Rare44.green_rare` (`Levels.terminal_rare`, `Levels.centre_green_rare`).
-/

noncomputable section
open scoped Classical
open Finset
open Rare44 (ind ind_pos ind_neg ind_nonneg)

namespace Levels44

section Walks
variable {D : Type*} [Fintype D]

/-- Number of walks of length `k` from `u` to `w`, each step passing to a retained child. -/
def walks (C : D → Finset D) : ℕ → D → D → ℝ
  | 0, u, w => if u = w then 1 else 0
  | k+1, u, w => ∑ j ∈ C u, walks C k j w

lemma walks_succ (C : D → Finset D) (k : ℕ) (u w : D) :
    walks C (k+1) u w = ∑ j ∈ C u, walks C k j w := rfl

lemma walks_nonneg (C : D → Finset D) : ∀ k u w, 0 ≤ walks C k u w
  | 0, u, w => by
      simp only [walks]
      split_ifs <;> norm_num
  | k+1, u, w => by
      rw [walks_succ]
      exact sum_nonneg fun j _ => walks_nonneg C k j w

lemma walks_zero_sum (C : D → Finset D) (u : D) (f : D → ℝ) :
    ∑ w, walks C 0 u w * f w = f u := by
  simp [walks]

lemma walks_succ_sum (C : D → Finset D) (k : ℕ) (u : D) (f : D → ℝ) :
    ∑ w, walks C (k+1) u w * f w = ∑ j ∈ C u, ∑ w, walks C k j w * f w := by
  simp only [walks_succ, sum_mul]
  exact sum_comm

/-- Branching at most `d` gives at most `d^k` walks of length `k` from any direction. -/
lemma walks_total (C : D → Finset D) (d : ℝ) (hd : 0 ≤ d) (hC : ∀ u, ((C u).card : ℝ) ≤ d) :
    ∀ k u, ∑ w, walks C k u w ≤ d ^ k
  | 0, u => by simp [walks]
  | k+1, u => by
      have h := walks_succ_sum C k u (fun _ => 1)
      simp only [mul_one] at h
      rw [h]
      calc ∑ j ∈ C u, ∑ w, walks C k j w ≤ ∑ _j ∈ C u, d ^ k :=
            sum_le_sum fun j _ => walks_total C d hd hC k j
        _ = (C u).card * d ^ k := by rw [sum_const, nsmul_eq_mul]
        _ ≤ d * d ^ k := mul_le_mul_of_nonneg_right (hC u) (pow_nonneg hd k)
        _ = d ^ (k+1) := by ring

end Walks

/-- The abstract level structure of `Levels.tex`.  `R ω s u` is the prediction `R_s(g,p)` at the
direction `u = (g,p)`, `T ω s u` is `g ∈ T_s`.  The children map and `D_*` are state-free. -/
structure Levels (Ω D : Type*) where
  C : D → Finset D
  R : Ω → ℕ → D → Prop
  T : Ω → ℕ → D → Prop
  Dstar : ℝ
  Dstar_pos : 0 < Dstar
  /-- `g ∉ T_1 ⇒ R_1(g,p)` (the deterministic coupon calculation). -/
  base : ∀ ω u, ¬ T ω 1 u → R ω 1 u
  /-- Outside `T_s` at most `D_*` retained children lie in `T_{s-1}`. -/
  few : ∀ ω s u, 2 ≤ s → ¬ T ω s u → (((C u).filter (T ω (s-1))).card : ℝ) ≤ Dstar

namespace Levels
variable {Ω D : Type*} [Fintype D] (L : Levels Ω D)

/-- `E_s(g,p)`: at most `s D_*` children fail `R_{s-1}`, and `R_s(g,p)` fails. -/
def E (ω : Ω) (s : ℕ) (u : D) : Prop :=
  (((L.C u).filter (fun j => ¬ L.R ω (s-1) j)).card : ℝ) ≤ s * L.Dstar ∧ ¬ L.R ω s u

/-- `B_s(g,p)`: `g ∉ T_s` and `R_s(g,p)` fails. -/
def B (ω : Ω) (s : ℕ) (u : D) : Prop := ¬ L.T ω s u ∧ ¬ L.R ω s u

lemma B_one (ω : Ω) (u : D) : ¬ L.B ω 1 u := fun h => h.2 (L.base ω u h.1)

/-- The pointwise recursion `B_s ≤ 1_{E_s} + D_*⁻¹ ∑_{j ∈ C(g,p)} B_{s-1}(j,g)`, `s ≥ 2`. -/
theorem recursion (ω : Ω) (s : ℕ) (hs : 2 ≤ s) (u : D) :
    ind (L.B ω s u) ≤ ind (L.E ω s u) + L.Dstar⁻¹ * ∑ j ∈ L.C u, ind (L.B ω (s-1) j) := by
  have hsum : 0 ≤ ∑ j ∈ L.C u, ind (L.B ω (s-1) j) := sum_nonneg fun j _ => ind_nonneg _
  have hinv : 0 < L.Dstar⁻¹ := inv_pos.mpr L.Dstar_pos
  by_cases hB : L.B ω s u
  swap
  · rw [ind_neg hB]; exact add_nonneg (ind_nonneg _) (mul_nonneg hinv.le hsum)
  by_cases hE : L.E ω s u
  · rw [ind_pos hB, ind_pos hE]; linarith [mul_nonneg hinv.le hsum]
  rw [ind_pos hB, ind_neg hE, zero_add]
  set F := (L.C u).filter (fun j => ¬ L.R ω (s-1) j) with hF
  have hmany : (s:ℝ) * L.Dstar < (F.card : ℝ) := by
    by_contra h
    exact hE ⟨not_lt.mp h, hB.2⟩
  have hT := L.few ω s u hs hB.1
  have hsplit : ((F.filter (fun j => L.T ω (s-1) j)).card : ℝ) +
      (F.filter (fun j => ¬ L.T ω (s-1) j)).card = F.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := F) (fun j => L.T ω (s-1) j)
  have hsub : ((F.filter (fun j => L.T ω (s-1) j)).card : ℝ) ≤
      ((L.C u).filter (L.T ω (s-1))).card := by
    exact_mod_cast card_le_card (fun j hj => by
      simp only [hF, mem_filter] at hj ⊢; exact ⟨hj.1.1, hj.2⟩)
  have hgood : ((F.filter (fun j => ¬ L.T ω (s-1) j)).card : ℝ) ≤
      ∑ j ∈ L.C u, ind (L.B ω (s-1) j) := by
    have e : ∑ j ∈ L.C u, ind (L.B ω (s-1) j) = (((L.C u).filter (L.B ω (s-1))).card : ℝ) := by
      simp only [ind]
      rw [sum_boole]
    rw [e]
    exact_mod_cast card_le_card (fun j hj => by
      simp only [hF, mem_filter, B] at hj ⊢; exact ⟨hj.1.1, hj.2, hj.1.2⟩)
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hD : L.Dstar ≤ ∑ j ∈ L.C u, ind (L.B ω (s-1) j) := by
    nlinarith [L.Dstar_pos]
  calc (1:ℝ) = L.Dstar⁻¹ * L.Dstar := (inv_mul_cancel₀ L.Dstar_pos.ne').symm
    _ ≤ L.Dstar⁻¹ * ∑ j ∈ L.C u, ind (L.B ω (s-1) j) := mul_le_mul_of_nonneg_left hD hinv.le

/-- Unfolding the recursion along walks: for `s = m+1`, with `B_1 = 0`. -/
theorem unfold (ω : Ω) : ∀ (m : ℕ) (u : D), ind (L.B ω (m+1) u) ≤
    ∑ k ∈ range m, L.Dstar⁻¹ ^ k * ∑ w, walks L.C k u w * ind (L.E ω (m+1-k) w)
  | 0, u => by rw [ind_neg (L.B_one ω u)]; simp
  | m+1, u => by
      have hr := L.recursion ω (m+1+1) (by omega) u
      rw [Nat.add_sub_cancel] at hr
      have hih : ∑ j ∈ L.C u, ind (L.B ω (m+1) j) ≤ ∑ j ∈ L.C u, ∑ k ∈ range m,
          L.Dstar⁻¹ ^ k * ∑ w, walks L.C k j w * ind (L.E ω (m+1-k) w) :=
        sum_le_sum fun j _ => unfold ω m j
      have hinv : 0 ≤ L.Dstar⁻¹ := (inv_pos.mpr L.Dstar_pos).le
      have e : ∑ k ∈ range m, L.Dstar⁻¹ ^ (k+1) *
            ∑ w, walks L.C (k+1) u w * ind (L.E ω (m+1+1-(k+1)) w) =
          L.Dstar⁻¹ * ∑ j ∈ L.C u, ∑ k ∈ range m,
            L.Dstar⁻¹ ^ k * ∑ w, walks L.C k j w * ind (L.E ω (m+1-k) w) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [walks_succ_sum, Nat.add_sub_add_right, mul_sum, mul_sum, pow_succ]
        refine sum_congr rfl fun j _ => by ring
      rw [sum_range_succ', e, pow_zero, one_mul, walks_zero_sum, Nat.sub_zero]
      linarith [mul_le_mul_of_nonneg_left hih hinv]

/-- The walk part of `(eq:terminal)` at `u`, window `j_* = m+1`. -/
def walkTerm (m : ℕ) (ω : Ω) (u : D) : ℝ :=
  ∑ k ∈ range m, ∑ w, L.Dstar⁻¹ ^ k * walks L.C k u w * ind (L.E ω (m+1-k) w)

lemma walkTerm_nonneg (m : ℕ) (ω : Ω) (u : D) : 0 ≤ L.walkTerm m ω u :=
  sum_nonneg fun k _ => sum_nonneg fun w _ =>
    mul_nonneg (mul_nonneg (pow_nonneg (inv_pos.mpr L.Dstar_pos).le k)
      (walks_nonneg L.C k u w)) (ind_nonneg _)

lemma unfold' (ω : Ω) (m : ℕ) (u : D) : ind (L.B ω (m+1) u) ≤ L.walkTerm m ω u := by
  refine (L.unfold ω m u).trans (le_of_eq ?_)
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun w _ => by ring

/-- `(eq:terminal)`, window `j_* = m+1`: a terminal site (`S` = short list, outside `T_{j_*}`)
either passes `R_{j_*}` or is covered by the walk events `E_{j_*-k}`, `k < j_*-1`. -/
theorem terminal (m : ℕ) (ω : Ω) (S : Ω → D → Prop) (u : D) :
    ind (S ω u ∧ ¬ L.T ω (m+1) u) ≤ ind (S ω u ∧ L.R ω (m+1) u) + L.walkTerm m ω u := by
  have h0 := L.walkTerm_nonneg m ω u
  by_cases ht : S ω u ∧ ¬ L.T ω (m+1) u
  · by_cases hR : L.R ω (m+1) u
    · rw [ind_pos ht, ind_pos ⟨ht.1, hR⟩]; linarith
    · have hB := L.unfold' ω m u
      rw [ind_pos (show L.B ω (m+1) u from ⟨ht.2, hR⟩)] at hB
      rw [ind_pos ht]; linarith [ind_nonneg (S ω u ∧ L.R ω (m+1) u)]
  · rw [ind_neg ht]; linarith [ind_nonneg (S ω u ∧ L.R ω (m+1) u)]

/-- Coefficient sum of the walk part: `∑_{k<m} D_*^{-k} #walks_k ≤ ∑_{k<m} (d/D_*)^k`. -/
theorem terminal_coef (m : ℕ) (d : ℝ) (hd : 0 ≤ d) (hC : ∀ u, ((L.C u).card : ℝ) ≤ d) (u : D) :
    ∑ k ∈ range m, ∑ w, L.Dstar⁻¹ ^ k * walks L.C k u w ≤ ∑ k ∈ range m, (d / L.Dstar) ^ k := by
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum, div_eq_mul_inv, mul_pow, mul_comm (d ^ k)]
  exact mul_le_mul_of_nonneg_left (walks_total L.C d hd hC k u)
    (pow_nonneg (inv_pos.mpr L.Dstar_pos).le k)

/-! ### `j_* = 5` -/

theorem terminal5 (ω : Ω) (S : Ω → D → Prop) (u : D) :
    ind (S ω u ∧ ¬ L.T ω 5 u) ≤ ind (S ω u ∧ L.R ω 5 u) +
      ∑ k ∈ range 4, ∑ w, L.Dstar⁻¹ ^ k * walks L.C k u w * ind (L.E ω (5-k) w) :=
  L.terminal 4 ω S u

theorem terminal5_coef (d : ℝ) (hd : 0 ≤ d) (hC : ∀ u, ((L.C u).card : ℝ) ≤ d) (u : D) :
    ∑ k ∈ range 4, ∑ w, L.Dstar⁻¹ ^ k * walks L.C k u w ≤
      1 + d / L.Dstar + (d / L.Dstar) ^ 2 + (d / L.Dstar) ^ 3 := by
  refine (L.terminal_coef 4 d hd hC u).trans (le_of_eq ?_)
  simp [sum_range_succ]

/-! ### The centre -/

/-- `A_z`: at least `h₀` retained children of the centre direction `z` have short lists and
pass `R_{j_*}`. -/
def A (m : ℕ) (ω : Ω) (S : Ω → D → Prop) (h0 : ℝ) (z : D) : Prop :=
  h0 ≤ (((L.C z).filter (fun u => S ω u ∧ L.R ω (m+1) u)).card : ℝ)

/-- If `z ∈ P_0` gives at least `D_0/2 + h₀` terminal retained children (only boundedly many
children were omitted), then off `A_z` at least `D_0/2` terminal children fail `R_{j_*}`. -/
theorem fail_of_count (m : ℕ) (ω : Ω) (S : Ω → D → Prop) (h0 D0 : ℝ) (z : D)
    (hcount : D0/2 + h0 ≤ (((L.C z).filter (fun u => S ω u ∧ ¬ L.T ω (m+1) u)).card : ℝ))
    (hA : ¬ L.A m ω S h0 z) :
    D0/2 ≤ (((L.C z).filter
      (fun u => S ω u ∧ ¬ L.T ω (m+1) u ∧ ¬ L.R ω (m+1) u)).card : ℝ) := by
  set G := (L.C z).filter (fun u => S ω u ∧ ¬ L.T ω (m+1) u) with hG
  have hsplit : ((G.filter (fun u => L.R ω (m+1) u)).card : ℝ) +
      (G.filter (fun u => ¬ L.R ω (m+1) u)).card = G.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := G) (fun u => L.R ω (m+1) u)
  have h1 : ((G.filter (fun u => L.R ω (m+1) u)).card : ℝ) ≤
      (((L.C z).filter (fun u => S ω u ∧ L.R ω (m+1) u)).card : ℝ) := by
    exact_mod_cast card_le_card (fun u hu => by
      simp only [hG, mem_filter] at hu ⊢; exact ⟨hu.1.1, hu.1.2.1, hu.2⟩)
  have h2 : ((G.filter (fun u => ¬ L.R ω (m+1) u)).card : ℝ) =
      (((L.C z).filter (fun u => S ω u ∧ ¬ L.T ω (m+1) u ∧ ¬ L.R ω (m+1) u)).card : ℝ) := by
    rw [hG, filter_filter]
    congr 3
    ext u
    simp only [and_assoc]
  have hA' : (((L.C z).filter (fun u => S ω u ∧ L.R ω (m+1) u)).card : ℝ) < h0 :=
    not_le.mp hA
  linarith

/-- The centre sum `∑_k ∑_w (2/D_0) D_*^{-k} walks_{k+1}(z,w) 1_{E_{j_*-k}(w)}`. -/
def centreTerm (m : ℕ) (D0 : ℝ) (ω : Ω) (z : D) : ℝ :=
  ∑ k ∈ range m, ∑ w, 2 / D0 * L.Dstar⁻¹ ^ k * walks L.C (k+1) z w * ind (L.E ω (m+1-k) w)

lemma centreTerm_eq (m : ℕ) (D0 : ℝ) (ω : Ω) (z : D) :
    L.centreTerm m D0 ω z = 2 / D0 * ∑ u ∈ L.C z, L.walkTerm m ω u := by
  calc L.centreTerm m D0 ω z = ∑ k ∈ range m, ∑ w, ∑ u ∈ L.C z,
        2 / D0 * (L.Dstar⁻¹ ^ k * walks L.C k u w * ind (L.E ω (m+1-k) w)) := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun w _ => ?_
        rw [walks_succ, mul_sum, sum_mul]
        exact sum_congr rfl fun u _ => by ring
    _ = ∑ k ∈ range m, ∑ u ∈ L.C z, ∑ w,
        2 / D0 * (L.Dstar⁻¹ ^ k * walks L.C k u w * ind (L.E ω (m+1-k) w)) :=
        sum_congr rfl fun k _ => sum_comm
    _ = ∑ u ∈ L.C z, ∑ k ∈ range m, ∑ w,
        2 / D0 * (L.Dstar⁻¹ ^ k * walks L.C k u w * ind (L.E ω (m+1-k) w)) := sum_comm
    _ = 2 / D0 * ∑ u ∈ L.C z, L.walkTerm m ω u := by
        simp only [walkTerm, mul_sum]

/-- `(eq:centre)`, pointwise: `1_{z ∈ P_0} ≤ 1_{A_z} + (2/D_0) ∑_{u ∈ C z} (walk terms at u)`. -/
theorem centre (m : ℕ) (ω : Ω) (S : Ω → D → Prop) (P0 Az : Prop) (D0 : ℝ) (hD0 : 0 < D0)
    (z : D)
    (hfail : P0 → ¬ Az → D0/2 ≤ (((L.C z).filter
      (fun u => S ω u ∧ ¬ L.T ω (m+1) u ∧ ¬ L.R ω (m+1) u)).card : ℝ)) :
    ind P0 ≤ ind Az + L.centreTerm m D0 ω z := by
  have hW : ∀ u, 0 ≤ L.walkTerm m ω u := L.walkTerm_nonneg m ω
  have hc0 : 0 ≤ L.centreTerm m D0 ω z := by
    rw [centreTerm_eq]
    exact mul_nonneg (by positivity) (sum_nonneg fun u _ => hW u)
  by_cases hP : P0
  swap
  · rw [ind_neg hP]; linarith [ind_nonneg Az]
  by_cases hA : Az
  · rw [ind_pos hP, ind_pos hA]; linarith
  rw [ind_pos hP, ind_neg hA, zero_add, centreTerm_eq]
  set F := (L.C z).filter (fun u => S ω u ∧ ¬ L.T ω (m+1) u ∧ ¬ L.R ω (m+1) u) with hF
  have hone : ∀ u ∈ F, 1 ≤ L.walkTerm m ω u := by
    intro u hu
    simp only [hF, mem_filter] at hu
    have h := L.terminal m ω S u
    rw [ind_pos ⟨hu.2.1, hu.2.2.1⟩, ind_neg (fun h' => hu.2.2.2 h'.2)] at h
    linarith
  have hsum : D0/2 ≤ ∑ u ∈ L.C z, L.walkTerm m ω u :=
    calc D0/2 ≤ (F.card : ℝ) := hfail hP hA
      _ = ∑ _u ∈ F, (1:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ u ∈ F, L.walkTerm m ω u := sum_le_sum hone
      _ ≤ ∑ u ∈ L.C z, L.walkTerm m ω u :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u _ _ => hW u
  have : 2 / D0 * (D0/2) = 1 := by field_simp
  calc (1:ℝ) = 2 / D0 * (D0/2) := this.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Coefficient sum at the centre: `1 + (2d/D_0) ∑_{k<m} (d/D_*)^k`, state-free. -/
theorem centre_coef (m : ℕ) (D0 : ℝ) (hD0 : 0 < D0) (d : ℝ) (hd : 0 ≤ d)
    (hC : ∀ u, ((L.C u).card : ℝ) ≤ d) (z : D) :
    1 + ∑ k ∈ range m, ∑ w, 2 / D0 * L.Dstar⁻¹ ^ k * walks L.C (k+1) z w ≤
      1 + 2 * d / D0 * ∑ k ∈ range m, (d / L.Dstar) ^ k := by
  have hinv : 0 ≤ L.Dstar⁻¹ := (inv_pos.mpr L.Dstar_pos).le
  simp only [add_le_add_iff_left, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  calc 2 / D0 * L.Dstar⁻¹ ^ k * ∑ w, walks L.C (k+1) z w
      ≤ 2 / D0 * L.Dstar⁻¹ ^ k * d ^ (k+1) :=
        mul_le_mul_of_nonneg_left (walks_total L.C d hd hC (k+1) z)
          (mul_nonneg (by positivity) (pow_nonneg hinv k))
    _ = 2 * d / D0 * (d / L.Dstar) ^ k := by
        rw [div_eq_mul_inv d, mul_pow, pow_succ]; ring

theorem centre5 (ω : Ω) (S : Ω → D → Prop) (P0 : Prop) (h0 D0 : ℝ) (hD0 : 0 < D0) (z : D)
    (hfail : P0 → ¬ L.A 4 ω S h0 z → D0/2 ≤ (((L.C z).filter
      (fun u => S ω u ∧ ¬ L.T ω 5 u ∧ ¬ L.R ω 5 u)).card : ℝ)) :
    ind P0 ≤ ind (L.A 4 ω S h0 z) +
      ∑ k ∈ range 4, ∑ w, 2 / D0 * L.Dstar⁻¹ ^ k * walks L.C (k+1) z w * ind (L.E ω (5-k) w) :=
  L.centre 4 ω S P0 _ D0 hD0 z hfail

theorem centre5_coef (D0 : ℝ) (hD0 : 0 < D0) (d : ℝ) (hd : 0 ≤ d)
    (hC : ∀ u, ((L.C u).card : ℝ) ≤ d) (z : D) :
    1 + ∑ k ∈ range 4, ∑ w, 2 / D0 * L.Dstar⁻¹ ^ k * walks L.C (k+1) z w ≤
      1 + 2 * d / D0 * (1 + d / L.Dstar + (d / L.Dstar) ^ 2 + (d / L.Dstar) ^ 3) := by
  refine (L.centre_coef 4 D0 hD0 d hd hC z).trans (le_of_eq ?_)
  simp [sum_range_succ]

/-! ### Finite event families (state-free coefficients) and the link to `Rare44` -/

/-- Coefficients of `(eq:terminal)` at `u`: `none` is the first event, `some (k,w)` is
`E_{j_*-k}(w)` with coefficient `D_*^{-k} walks_k(u,w)`. -/
def termCoef (m : ℕ) (u : D) : Option (Fin m × D) → ℝ
  | none => 1
  | some (k, w) => L.Dstar⁻¹ ^ (k : ℕ) * walks L.C k u w

def termEv (m : ℕ) (ω : Ω) (S : Ω → D → Prop) (u : D) : Option (Fin m × D) → Prop
  | none => S ω u ∧ L.R ω (m+1) u
  | some (k, w) => L.E ω (m+1-k) w

lemma termCoef_nonneg (m : ℕ) (u : D) : ∀ a, 0 ≤ L.termCoef m u a
  | none => zero_le_one
  | some _ => mul_nonneg (pow_nonneg (inv_pos.mpr L.Dstar_pos).le _) (walks_nonneg _ _ _ _)

lemma sum_option_fin (m : ℕ) (f0 : ℝ) (f : ℕ → D → ℝ) :
    ∑ a : Option (Fin m × D), (match a with | none => f0 | some (k, w) => f k w) =
      f0 + ∑ k ∈ range m, ∑ w, f k w := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ w, f k w)]

theorem terminal_family (m : ℕ) (ω : Ω) (S : Ω → D → Prop) (u : D) :
    ind (S ω u ∧ ¬ L.T ω (m+1) u) ≤
      ∑ a, L.termCoef m u a * ind (L.termEv m ω S u a) := by
  have h := sum_option_fin (D := D) m (ind (S ω u ∧ L.R ω (m+1) u))
    (fun k w => L.Dstar⁻¹ ^ k * walks L.C k u w * ind (L.E ω (m+1-k) w))
  have e : ∑ a, L.termCoef m u a * ind (L.termEv m ω S u a) =
      ∑ a : Option (Fin m × D), (match a with
        | none => ind (S ω u ∧ L.R ω (m+1) u)
        | some (k, w) => L.Dstar⁻¹ ^ (k : ℕ) * walks L.C k u w * ind (L.E ω (m+1-k) w)) := by
    refine sum_congr rfl fun a _ => ?_
    rcases a with _ | ⟨k, w⟩
    · simp [termCoef, termEv]
    · rfl
  rw [e, h]
  exact L.terminal m ω S u

theorem terminal_family_coef (m : ℕ) (d : ℝ) (hd : 0 ≤ d) (hC : ∀ u, ((L.C u).card : ℝ) ≤ d)
    (u : D) : ∑ a, L.termCoef m u a ≤ 1 + ∑ k ∈ range m, (d / L.Dstar) ^ k := by
  have h := sum_option_fin (D := D) m 1 (fun k w => L.Dstar⁻¹ ^ k * walks L.C k u w)
  have e : ∑ a, L.termCoef m u a = ∑ a : Option (Fin m × D), (match a with
        | none => (1:ℝ)
        | some (k, w) => L.Dstar⁻¹ ^ (k : ℕ) * walks L.C k u w) := by
    refine sum_congr rfl fun a _ => ?_
    rcases a with _ | ⟨k, w⟩ <;> rfl
  rw [e, h]
  linarith [L.terminal_coef m d hd hC u]

/-- `(eq:terminal)` integrated: given experiments under which each event of the family has
conditional probability `≤ p a` (the one-step inputs), the terminal sites at `u` have mass
`≤ (∑_a c_a p_a) |Ω|`; with `p none ≤ p₁`, `p (some _) ≤ p₂` this is
`≤ (p₁ + p₂ ∑_{k<m} (d/D_*)^k) |Ω|`. -/
theorem terminal_rare [Fintype Ω] (m : ℕ) (S : Ω → D → Prop) (u : D)
    (X : Option (Fin m × D) → Rare44.Experiment Ω) (p : Option (Fin m × D) → ℝ)
    (hp : ∀ a ω, (X a).hit (fun ω' => L.termEv m ω' S u a) ω ≤ p a)
    (d : ℝ) (hd : 0 ≤ d) (hC : ∀ u, ((L.C u).card : ℝ) ≤ d) (p₁ p₂ : ℝ) (hp₂ : 0 ≤ p₂)
    (h₁ : p none ≤ p₁) (h₂ : ∀ k w, p (some (k, w)) ≤ p₂) :
    Rare44.mass (fun ω => S ω u ∧ ¬ L.T ω (m+1) u) ≤
      (p₁ + p₂ * ∑ k ∈ range m, (d / L.Dstar) ^ k) * Fintype.card Ω := by
  have h := Rare44.majorised_rare (fun ω => S ω u ∧ ¬ L.T ω (m+1) u) (L.termCoef m u)
    (L.termCoef_nonneg m u) (fun a ω => L.termEv m ω S u a) X p hp
    (fun ω hT => by have := L.terminal_family m ω S u; rwa [ind_pos hT] at this)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [Fintype.sum_option]
  have hs : ∑ a : Fin m × D, L.termCoef m u (some a) * p (some a) ≤
      p₂ * ∑ a : Fin m × D, L.termCoef m u (some a) := by
    rw [mul_sum]
    exact sum_le_sum fun a _ => by
      rw [mul_comm p₂]
      exact mul_le_mul_of_nonneg_left (h₂ a.1 a.2) (L.termCoef_nonneg m u _)
  have hc := L.terminal_family_coef m d hd hC u
  rw [Fintype.sum_option] at hc
  have hc' : ∑ a : Fin m × D, L.termCoef m u (some a) ≤ ∑ k ∈ range m, (d / L.Dstar) ^ k := by
    have : L.termCoef m u none = 1 := rfl
    linarith
  have : L.termCoef m u none * p none ≤ p₁ := by
    show 1 * p none ≤ p₁
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hc' hp₂]

/-- Coefficients of `(eq:centre)` at the centre direction `z`: `none` is `A_z` with
coefficient one, `some (k,w)` is `E_{j_*-k}(w)` with `(2/D_0) D_*^{-k} walks_{k+1}(z,w)`. -/
def centreCoef (m : ℕ) (D0 : ℝ) (z : D) : Option (Fin m × D) → ℝ
  | none => 1
  | some (k, w) => 2 / D0 * L.Dstar⁻¹ ^ (k : ℕ) * walks L.C (k+1) z w

def centreEv (m : ℕ) (ω : Ω) (S : Ω → D → Prop) (h0 : ℝ) (z : D) : Option (Fin m × D) → Prop
  | none => L.A m ω S h0 z
  | some (k, w) => L.E ω (m+1-k) w

lemma centreCoef_nonneg (m : ℕ) (D0 : ℝ) (hD0 : 0 < D0) (z : D) :
    ∀ a, 0 ≤ L.centreCoef m D0 z a
  | none => zero_le_one
  | some _ => mul_nonneg (mul_nonneg (by positivity)
      (pow_nonneg (inv_pos.mpr L.Dstar_pos).le _)) (walks_nonneg _ _ _ _)

theorem centre_family (m : ℕ) (ω : Ω) (S : Ω → D → Prop) (P0 : Prop) (h0 D0 : ℝ)
    (hD0 : 0 < D0) (z : D)
    (hfail : P0 → ¬ L.A m ω S h0 z → D0/2 ≤ (((L.C z).filter
      (fun u => S ω u ∧ ¬ L.T ω (m+1) u ∧ ¬ L.R ω (m+1) u)).card : ℝ)) :
    ind P0 ≤ ∑ a, L.centreCoef m D0 z a * ind (L.centreEv m ω S h0 z a) := by
  have h := sum_option_fin (D := D) m (ind (L.A m ω S h0 z))
    (fun k w => 2 / D0 * L.Dstar⁻¹ ^ k * walks L.C (k+1) z w * ind (L.E ω (m+1-k) w))
  have e : ∑ a, L.centreCoef m D0 z a * ind (L.centreEv m ω S h0 z a) =
      ∑ a : Option (Fin m × D), (match a with
        | none => ind (L.A m ω S h0 z)
        | some (k, w) => 2 / D0 * L.Dstar⁻¹ ^ (k : ℕ) * walks L.C (k+1) z w *
            ind (L.E ω (m+1-k) w)) := by
    refine sum_congr rfl fun a _ => ?_
    rcases a with _ | ⟨k, w⟩
    · simp [centreCoef, centreEv]
    · rfl
  rw [e, h]
  exact L.centre m ω S P0 _ D0 hD0 z hfail

theorem centre_family_coef (m : ℕ) (D0 : ℝ) (hD0 : 0 < D0) (d : ℝ) (hd : 0 ≤ d)
    (hC : ∀ u, ((L.C u).card : ℝ) ≤ d) (z : D) :
    ∑ a, L.centreCoef m D0 z a ≤ 1 + 2 * d / D0 * ∑ k ∈ range m, (d / L.Dstar) ^ k := by
  have h := sum_option_fin (D := D) m 1 (fun k w => 2 / D0 * L.Dstar⁻¹ ^ k * walks L.C (k+1) z w)
  have e : ∑ a, L.centreCoef m D0 z a = ∑ a : Option (Fin m × D), (match a with
        | none => (1:ℝ)
        | some (k, w) => 2 / D0 * L.Dstar⁻¹ ^ (k : ℕ) * walks L.C (k+1) z w) := by
    refine sum_congr rfl fun a _ => ?_
    rcases a with _ | ⟨k, w⟩ <;> rfl
  rw [e, h]
  exact L.centre_coef m D0 hD0 d hd hC z

/-- Link to `Rare44.green_rare`: centres `z : V` sit at directions `ctr z`; `(eq:centre)` is
discharged by `centre_family`, and `Λ = 1 + (2d/D_0) ∑_{k<m} (d/D_*)^k`.  Remaining inputs: the
Green/mass hypotheses on `J`, the one-step rare bounds `hp`, and the weight comparison. -/
theorem centre_green_rare [Fintype Ω] {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (S : Ω → D → Prop) (h0 D0 : ℝ) (hD0 : 0 < D0) (d : ℝ) (hd : 0 ≤ d)
    (hC : ∀ u, ((L.C u).card : ℝ) ≤ d) (ctr : V → D)
    (J : Ω → Prop) (x : V)
    (Lk R : Ω → V → V → ℝ) (T P0 : Ω → V → Prop) (ε : ℝ) (hε : ε ≤ 3/8)
    (hR : ∀ ω, J ω → ∀ u v, 0 ≤ R ω u v) (hL : ∀ ω, J ω → ∀ u v, 0 ≤ Lk ω u v)
    (hRL : ∀ ω, J ω → ∀ u v, R ω u v = (if u = v then 1 else 0) + ∑ w, R ω u w * Lk ω w v)
    (hPT : ∀ ω, J ω → ∀ z, P0 ω z → T ω z)
    (hleak : ∀ ω, J ω → ∀ w, ∑ z ∈ univ.filter (fun z => ¬ T ω z), Lk ω w z ≤ ε)
    (hsend : ∀ ω, J ω → ∀ z, T ω z → ¬ P0 ω z → 8 ≤ ∑ y, Lk ω z y)
    (hx : ∀ ω, J ω → T ω x)
    (mw : V → Ω → ℝ) (hm : ∀ z ω, 0 ≤ mw z ω) (hrow : ∀ ω, ∑ z, mw z ω ≤ 1)
    (hmJ : ∀ ω, J ω → ∀ z, mw z ω = R ω x z / ∑ y, R ω x y)
    (hfail : ∀ ω, J ω → ∀ z, P0 ω z → ¬ L.A m ω S h0 (ctr z) →
      D0/2 ≤ (((L.C (ctr z)).filter
        (fun u => S ω u ∧ ¬ L.T ω (m+1) u ∧ ¬ L.R ω (m+1) u)).card : ℝ))
    (X : V → Option (Fin m × D) → Rare44.Experiment Ω) (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ z a ω, (X z a).hit (fun ω' => L.centreEv m ω' S h0 (ctr z) a) ω ≤ p)
    (K : ℝ) (hK : 0 ≤ K)
    (hcomp : ∀ z a ω ω', 0 < (X z a).P ω ω' → J ω' → mw z ω' ≤ K * mw z ω) :
    Rare44.mass J ≤ 2 * K * p * (1 + 2 * d / D0 * ∑ k ∈ range m, (d / L.Dstar) ^ k) *
      Fintype.card Ω := by
  have hΛ0 : 0 ≤ 1 + 2 * d / D0 * ∑ k ∈ range m, (d / L.Dstar) ^ k :=
    add_nonneg zero_le_one (mul_nonneg (by positivity)
      (sum_nonneg fun k _ => pow_nonneg (div_nonneg hd L.Dstar_pos.le) k))
  exact Rare44.green_rare J x Lk R T P0 ε hε hR hL hRL hPT hleak hsend hx mw hm hrow hmJ
    (fun z a => L.centreCoef m D0 (ctr z) a) (fun z a => L.centreCoef_nonneg m D0 hD0 (ctr z) a)
    (fun z a ω => L.centreEv m ω S h0 (ctr z) a)
    (fun ω hJ z hP => by
      have h := L.centre_family m ω S (P0 ω z) h0 D0 hD0 (ctr z) (hfail ω hJ z)
      rwa [ind_pos hP] at h)
    X p hp0 hp K hK hcomp _ hΛ0 (fun z => L.centre_family_coef m D0 hD0 d hd hC (ctr z))

end Levels
end Levels44

#print axioms Levels44.walks_total
#print axioms Levels44.Levels.recursion
#print axioms Levels44.Levels.unfold
#print axioms Levels44.Levels.terminal
#print axioms Levels44.Levels.terminal5
#print axioms Levels44.Levels.terminal5_coef
#print axioms Levels44.Levels.fail_of_count
#print axioms Levels44.Levels.centre
#print axioms Levels44.Levels.centre5
#print axioms Levels44.Levels.centre5_coef
#print axioms Levels44.Levels.terminal_family
#print axioms Levels44.Levels.terminal_family_coef
#print axioms Levels44.Levels.terminal_rare
#print axioms Levels44.Levels.centre_family
#print axioms Levels44.Levels.centre_family_coef
#print axioms Levels44.Levels.centre_green_rare
