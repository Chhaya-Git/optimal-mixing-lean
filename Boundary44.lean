module
public import Levels44

@[expose] public section

set_option linter.unusedSectionVars false

/-! # Boundary44: the terminal-site bridge of `Sweep.tex` to `Levels44` and `Green44`

Finite vertex type `V`, neighbourhoods `N : V → Finset V`, short sites `T0`.

* `lev`                 : `T_0 = T0`, `T_{i+1} = {v : |N(v) ∩ T_i| > D_*}` with `D_* = 2 D_0`.
* `inT`, `terminal`, `P` : `T = ⋃_{i=1}^{m+1} T_i`, terminal `= T_0 \ T_{m+1}`, and
                          `P = T ∩ {v : ≥ D_0 terminal neighbours}` (intersection with `T`).
* `boundary`            : every `v ∈ T \ P` has more than `D_0` neighbours in `T`.
* `Lw`                  : `L = (8/D_0) diag(t) A diag(t)`, `t = 1` on `T`, `β` elsewhere.
* `row_lower`, `leak`, `leak_le` : rows of `T \ P` send `≥ 8`; rows leak `≤ 8βd/D_0 ≤ 3/8`.
* `beta_exists`         : a `β ∈ (0,1]` with `64 β d ≤ 3 D_0`.
* `mass_half`           : `Green44.mass_bound_normalized` gives `∑_{z ∈ P} m^x_z ≥ 1/2`, `x ∈ T`.
* `Setup`, `Setup.toLevels` : children inside neighbourhoods (injectively) give the `few` field of
                          `Levels44.Levels`; the coupon base `g ∉ T_1 ⇒ R_1` is an input.
* `Setup.hfail`, `Setup.hfail_ceil` : the `hfail` hypothesis of `Levels44` from a centre whose
                          children cover all but `≤ D_0/4` neighbours, `h_0 = ⌈D_0/4⌉`.
* `Setup.centre_green_rare` : `Levels.centre_green_rare` with `hPT`, `hleak`, `hsend`, `hfail`
                          and the branching bound discharged.
-/

noncomputable section
open scoped Classical
open Finset
open Rare44 (ind ind_pos ind_neg ind_nonneg)

namespace Boundary44

section Sweep
variable {V : Type*}

/-- Level sets: `T_0 = T0`, `T_{i+1} = {v : D_s < |N(v) ∩ T_i|}`. -/
def lev (N : V → Finset V) (T0 : V → Prop) (Ds : ℕ) : ℕ → V → Prop
  | 0 => T0
  | i+1 => fun v => Ds < ((N v).filter (lev N T0 Ds i)).card

lemma lev_zero (N : V → Finset V) (T0 : V → Prop) (Ds : ℕ) : lev N T0 Ds 0 = T0 := rfl

lemma lev_succ (N : V → Finset V) (T0 : V → Prop) (Ds i : ℕ) (v : V) :
    lev N T0 Ds (i+1) v ↔ Ds < ((N v).filter (lev N T0 Ds i)).card := Iff.rfl

/-- `T = ⋃_{i=1}^{m+1} T_i`, with `D_* = 2 D_0`. -/
def inT (N : V → Finset V) (T0 : V → Prop) (D0 m : ℕ) (v : V) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ m+1 ∧ lev N T0 (2 * D0) i v

/-- Terminal sites: short and outside `T_{m+1}`. -/
def terminal (N : V → Finset V) (T0 : V → Prop) (D0 m : ℕ) (v : V) : Prop :=
  T0 v ∧ ¬ lev N T0 (2 * D0) (m+1) v

/-- `P = T ∩ P_0`, `P_0` the sites with at least `D_0` terminal neighbours. -/
def P (N : V → Finset V) (T0 : V → Prop) (D0 m : ℕ) (v : V) : Prop :=
  inT N T0 D0 m v ∧ D0 ≤ ((N v).filter (terminal N T0 D0 m)).card

lemma P_inT {N : V → Finset V} {T0 : V → Prop} {D0 m : ℕ} {v : V} (h : P N T0 D0 m v) :
    inT N T0 D0 m v := h.1

/-- Every `v ∈ T \ P` has more than `D_0` neighbours in `T`.  For `v ∈ T_1` the short
neighbours split into terminal ones (fewer than `D_0`, since `v ∉ P`) and ones in `T_{m+1} ⊆ T`. -/
theorem boundary (N : V → Finset V) (T0 : V → Prop) (D0 m : ℕ) (v : V)
    (hv : inT N T0 D0 m v) (hP : ¬ P N T0 D0 m v) :
    D0 < ((N v).filter (inT N T0 D0 m)).card := by
  obtain ⟨i, hi1, him, hlev⟩ := hv
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [lev_succ] at hlev
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hterm : ((N v).filter (terminal N T0 D0 m)).card < D0 := by
      by_contra h
      exact hP ⟨⟨1, le_refl _, him, hlev⟩, not_lt.mp h⟩
    have hsub : (N v).filter (lev N T0 (2 * D0) 0) ⊆
        (N v).filter (terminal N T0 D0 m) ∪ (N v).filter (inT N T0 D0 m) := by
      intro w hw
      rw [mem_filter] at hw
      rw [mem_union, mem_filter, mem_filter]
      by_cases hl : lev N T0 (2 * D0) (m+1) w
      · exact Or.inr ⟨hw.1, m+1, by omega, le_refl _, hl⟩
      · exact Or.inl ⟨hw.1, (⟨hw.2, hl⟩ : T0 w ∧ _)⟩
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  · have hsub : (N v).filter (lev N T0 (2 * D0) k) ⊆ (N v).filter (inT N T0 D0 m) := by
      intro w hw
      rw [mem_filter] at hw ⊢
      exact ⟨hw.1, k, hk, by omega, hw.2⟩
    have := card_le_card hsub
    omega

end Sweep

section Weights
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `t_v = 1` on `T`, `β` elsewhere. -/
def tw (T : V → Prop) (β : ℝ) (v : V) : ℝ := if T v then 1 else β

/-- `L = (8/D_0) diag(t) A diag(t)`. -/
def Lw (N : V → Finset V) (T : V → Prop) (D0 β : ℝ) (x y : V) : ℝ :=
  8 / D0 * (tw T β x * tw T β y) * (if y ∈ N x then 1 else 0)

lemma tw_nonneg (T : V → Prop) {β : ℝ} (hβ : 0 ≤ β) (v : V) : 0 ≤ tw T β v := by
  unfold tw; split_ifs <;> linarith

lemma tw_le_one (T : V → Prop) {β : ℝ} (hβ1 : β ≤ 1) (v : V) : tw T β v ≤ 1 := by
  unfold tw; split_ifs <;> linarith

lemma ite_nonneg' (p : Prop) [Decidable p] : (0:ℝ) ≤ if p then 1 else 0 := by
  split_ifs <;> norm_num

lemma Lw_nonneg (N : V → Finset V) (T : V → Prop) {D0 β : ℝ} (hD0 : 0 ≤ D0) (hβ : 0 ≤ β)
    (x y : V) : 0 ≤ Lw N T D0 β x y :=
  mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hD0)
    (mul_nonneg (tw_nonneg T hβ x) (tw_nonneg T hβ y))) (ite_nonneg' _)

lemma Lw_symm (N : V → Finset V) (hN : ∀ x y, y ∈ N x ↔ x ∈ N y) (T : V → Prop) (D0 β : ℝ)
    (x y : V) : Lw N T D0 β x y = Lw N T D0 β y x := by
  unfold Lw
  simp only [hN x y]
  ring

/-- Row lower bound: a row in `T` with at least `D_0` neighbours in `T` sends at least `8`. -/
theorem row_lower (N : V → Finset V) (T : V → Prop) {D0 β : ℝ} (hD0 : 0 < D0) (hβ : 0 ≤ β)
    (z : V) (hz : T z) (hdeg : D0 ≤ (((N z).filter T).card : ℝ)) :
    8 ≤ ∑ y, Lw N T D0 β z y := by
  have h1 : ∀ y, 8 / D0 * (if y ∈ N z ∧ T y then 1 else 0) ≤ Lw N T D0 β z y := by
    intro y
    by_cases hy : y ∈ N z ∧ T y
    · simp [Lw, tw, hy, hz]
    · simp only [hy, ite_false, mul_zero]; exact Lw_nonneg N T hD0.le hβ z y
  have h2 : ∑ y, (if y ∈ N z ∧ T y then (1:ℝ) else 0) = (((N z).filter T).card : ℝ) := by
    rw [sum_boole]
    congr 2
    ext y
    simp
  calc (8:ℝ) = 8 / D0 * D0 := by field_simp
    _ ≤ 8 / D0 * (((N z).filter T).card : ℝ) :=
        mul_le_mul_of_nonneg_left hdeg (div_nonneg (by norm_num) hD0.le)
    _ = ∑ y, 8 / D0 * (if y ∈ N z ∧ T y then 1 else 0) := by rw [← mul_sum, h2]
    _ ≤ _ := sum_le_sum fun y _ => h1 y

/-- Leakage: with `β ≤ 1` and degrees `≤ d`, each row sends at most `8βd/D_0` outside `T`. -/
theorem leak (N : V → Finset V) (T : V → Prop) {D0 β : ℝ} (d : ℝ) (hD0 : 0 < D0) (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1) (hdeg : ∀ w, ((N w).card : ℝ) ≤ d) (w : V) :
    ∑ z ∈ univ.filter (fun z => ¬ T z), Lw N T D0 β w z ≤ 8 * β * d / D0 := by
  have hc : 0 ≤ 8 / D0 * β := mul_nonneg (div_nonneg (by norm_num) hD0.le) hβ
  have h1 : ∀ z ∈ univ.filter (fun z => ¬ T z),
      Lw N T D0 β w z ≤ 8 / D0 * β * (if z ∈ N w then 1 else 0) := by
    intro z hz
    rw [mem_filter] at hz
    have ht : tw T β z = β := by simp [tw, hz.2]
    unfold Lw
    rw [ht]
    have h0 := tw_nonneg T hβ w
    have h1 := tw_le_one T hβ1 w
    have hi := ite_nonneg' (z ∈ N w)
    have hb : tw T β w * β ≤ β := by nlinarith
    have hc8 : 0 ≤ 8 / D0 := div_nonneg (by norm_num) hD0.le
    calc 8 / D0 * (tw T β w * β) * (if z ∈ N w then 1 else 0)
        = (8 / D0 * (if z ∈ N w then 1 else 0)) * (tw T β w * β) := by ring
      _ ≤ (8 / D0 * (if z ∈ N w then 1 else 0)) * β :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg hc8 hi)
      _ = 8 / D0 * β * (if z ∈ N w then 1 else 0) := by ring
  calc ∑ z ∈ univ.filter (fun z => ¬ T z), Lw N T D0 β w z
      ≤ ∑ z ∈ univ.filter (fun z => ¬ T z), 8 / D0 * β * (if z ∈ N w then (1:ℝ) else 0) :=
        sum_le_sum h1
    _ ≤ ∑ z, 8 / D0 * β * (if z ∈ N w then (1:ℝ) else 0) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun z _ _ => mul_nonneg hc (ite_nonneg' _))
    _ = 8 / D0 * β * (N w).card := by
        rw [← mul_sum, sum_boole]
        congr 3
        ext y
        simp
    _ ≤ 8 / D0 * β * d := mul_le_mul_of_nonneg_left (hdeg w) hc
    _ = 8 * β * d / D0 := by ring

lemma leak_le {D0 β d : ℝ} (hD0 : 0 < D0) (hβd : 64 * β * d ≤ 3 * D0) :
    8 * β * d / D0 ≤ 3 / 8 := by
  rw [div_le_iff₀ hD0]; linarith

/-- A suitable `β`: `0 < β ≤ 1` and `64 β d ≤ 3 D_0`. (The manuscript's `β = d^{-3}` also works
once `d` is large.) -/
theorem beta_exists {D0 d : ℝ} (hD0 : 0 < D0) (hd : 0 ≤ d) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ 64 * β * d ≤ 3 * D0 := by
  set q := 3 * D0 / (64 * (d + 1)) with hq
  have hpos : 0 < 64 * (d + 1) := by linarith
  have hq0 : 0 < q := div_pos (by linarith) hpos
  have hqe : q * (64 * (d + 1)) = 3 * D0 := by rw [hq]; field_simp
  refine ⟨min 1 q, lt_min one_pos hq0, min_le_left _ _, ?_⟩
  have hm : min 1 q ≤ q := min_le_right _ _
  have hm0 : 0 ≤ min 1 q := (lt_min one_pos hq0).le
  nlinarith

/-- `(eq:mass)` for the sweep: for `x ∈ T`, the normalised resolvent row puts mass `≥ 1/2` on `P`. -/
theorem mass_half (N : V → Finset V) (T0 : V → Prop) (D0 m : ℕ) (hD0 : 0 < D0)
    (β d : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hβd : 64 * β * d ≤ 3 * D0)
    (hdeg : ∀ w, ((N w).card : ℝ) ≤ d)
    (Z : V → V → ℝ) (hZ : ∀ x y, 0 ≤ Z x y)
    (hZL : ∀ x y, Z x y = (if x = y then 1 else 0) +
      ∑ w, Z x w * Lw N (inT N T0 D0 m) D0 β w y)
    (x : V) (hx : inT N T0 D0 m x) :
    1 / 2 ≤ ∑ z ∈ univ.filter (P N T0 D0 m), Z x z / ∑ y, Z x y := by
  have hD0r : (0:ℝ) < D0 := by exact_mod_cast hD0
  have h := Green44.mass_bound_normalized (Lw N (inT N T0 D0 m) D0 β) Z hZ
    (Lw_nonneg N _ hD0r.le hβ) hZL (inT N T0 D0 m) (P N T0 D0 m) (fun z hz => hz.1) (3/8)
    (fun w => (leak N _ d hD0r hβ hβ1 hdeg w).trans (leak_le hD0r hβd))
    (fun z hz hP => row_lower N _ hD0r hβ z hz
      (by exact_mod_cast (boundary N T0 D0 m z hz hP).le)) x hx
  linarith

end Weights

/-! ### The link to `Levels44.Levels` -/

/-- Sweep data with directions `D`: each direction has a vertex `vtx`, and its retained children
are directions whose vertices are distinct neighbours.  `R` are the predictions; `base` is the
deterministic coupon calculation `g ∉ T_1 ⇒ R_1(g,p)`, taken as input. -/
structure Setup (Ω V D : Type*) where
  N : V → Finset V
  T0 : Ω → V → Prop
  D0 : ℕ
  D0_pos : 0 < D0
  vtx : D → V
  C : D → Finset D
  child_nbr : ∀ u, ∀ j ∈ C u, vtx j ∈ N (vtx u)
  child_inj : ∀ u, Set.InjOn vtx (C u)
  R : Ω → ℕ → D → Prop
  base : ∀ ω u, ¬ lev N (T0 ω) (2 * D0) 1 (vtx u) → R ω 1 u

namespace Setup
variable {Ω V D : Type*} [Fintype V] [DecidableEq V] (S : Setup Ω V D)

/-- `v` is not the vertex of any retained child of the direction `cz`. -/
def missed (cz : D) (v : V) : Prop := ∀ u ∈ S.C cz, S.vtx u ≠ v

/-- Short list at the vertex of a direction. -/
def short (ω : Ω) (u : D) : Prop := S.T0 ω (S.vtx u)

lemma D0_pos_real : (0:ℝ) < S.D0 := by exact_mod_cast S.D0_pos

/-- Children of `u` lying in a set `Q` inject into neighbours of `vtx u` in `Q`. -/
lemma card_children_le (u : D) (Q : V → Prop) :
    ((S.C u).filter (fun j => Q (S.vtx j))).card ≤ ((S.N (S.vtx u)).filter Q).card := by
  have h1 : (((S.C u).filter (fun j => Q (S.vtx j))).image S.vtx).card =
      ((S.C u).filter (fun j => Q (S.vtx j))).card :=
    card_image_of_injOn ((S.child_inj u).mono (coe_subset.mpr (filter_subset _ _)))
  have h2 : ((S.C u).filter (fun j => Q (S.vtx j))).image S.vtx ⊆ (S.N (S.vtx u)).filter Q := by
    intro v hv
    rw [mem_image] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [mem_filter] at hj ⊢
    exact ⟨S.child_nbr u j hj.1, hj.2⟩
  rw [← h1]
  exact card_le_card h2

/-- The `few` field: outside `T_s` at most `D_* = 2 D_0` children lie in `T_{s-1}`. -/
theorem few (ω : Ω) (s : ℕ) (u : D) (hs : 1 ≤ s)
    (h : ¬ lev S.N (S.T0 ω) (2 * S.D0) s (S.vtx u)) :
    (((S.C u).filter (fun j => lev S.N (S.T0 ω) (2 * S.D0) (s-1) (S.vtx j))).card : ℝ) ≤
      2 * S.D0 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [lev_succ, not_lt] at h
  rw [Nat.add_sub_cancel]
  have := (S.card_children_le u (lev S.N (S.T0 ω) (2 * S.D0) k)).trans h
  exact_mod_cast this

/-- Branching: at most `d` children when degrees are at most `d`. -/
lemma card_C_le (d : ℝ) (hdeg : ∀ w, ((S.N w).card : ℝ) ≤ d) (u : D) :
    ((S.C u).card : ℝ) ≤ d := by
  have h := S.card_children_le u (fun _ => True)
  have h' : (S.C u).card ≤ (S.N (S.vtx u)).card := by simpa using h
  exact (Nat.cast_le.mpr h').trans (hdeg _)

/-- The abstract level structure of `Levels44`, with `T ω s u := vtx u ∈ T_s` and `D_* = 2 D_0`. -/
def toLevels : Levels44.Levels Ω D where
  C := S.C
  R := S.R
  T := fun ω s u => lev S.N (S.T0 ω) (2 * S.D0) s (S.vtx u)
  Dstar := 2 * S.D0
  Dstar_pos := by have := S.D0_pos_real; linarith
  base := S.base
  few := fun ω s u hs h => S.few ω s u (by omega) h

/-- `hfail` of `Levels44.centre`: if `z ∈ P`, the children of the centre direction `cz` cover all
but `≤ D_0/4` neighbours of `z`, and fewer than `h_0` children pass (`¬ A_z`), where any integer
below `h_0` is at most `D_0/4`, then at least `D_0/2` terminal children fail `R_{m+1}`. -/
theorem hfail (ω : Ω) (m : ℕ) (h0 : ℝ) (hh0 : ∀ n : ℕ, (n:ℝ) < h0 → (n:ℝ) ≤ S.D0 / 4)
    (z : V) (cz : D) (hcz : S.vtx cz = z)
    (hcov : (((S.N z).filter (S.missed cz)).card : ℝ) ≤ S.D0 / 4)
    (hP : P S.N (S.T0 ω) S.D0 m z) (hA : ¬ S.toLevels.A m ω S.short h0 cz) :
    (S.D0 : ℝ) / 2 ≤ (((S.toLevels.C cz).filter (fun u => S.short ω u ∧
      ¬ S.toLevels.T ω (m+1) u ∧ ¬ S.toLevels.R ω (m+1) u)).card : ℝ) := by
  subst hcz
  have hpass : ((((S.C cz).filter (fun u => S.short ω u ∧ S.R ω (m+1) u)).card : ℕ) : ℝ) ≤
      S.D0 / 4 := hh0 _ (not_le.mp hA)
  set G := (S.C cz).filter
    (fun u => S.short ω u ∧ ¬ lev S.N (S.T0 ω) (2 * S.D0) (m+1) (S.vtx u)) with hG
  -- terminal neighbours are missed neighbours or vertices of terminal children
  have hcover : (S.N (S.vtx cz)).filter (terminal S.N (S.T0 ω) S.D0 m) ⊆
      (S.N (S.vtx cz)).filter (S.missed cz) ∪ G.image S.vtx := by
    intro v hv
    rw [mem_filter] at hv
    rw [mem_union, mem_filter]
    by_cases hi : S.missed cz v
    · exact Or.inl ⟨hv.1, hi⟩
    · right
      simp only [missed, ne_eq, not_forall, not_not] at hi
      obtain ⟨u, hu, rfl⟩ := hi
      rw [mem_image]
      exact ⟨u, by rw [hG, mem_filter]; exact ⟨hu, hv.2⟩, rfl⟩
  have hc1 : ((S.N (S.vtx cz)).filter (terminal S.N (S.T0 ω) S.D0 m)).card ≤
      ((S.N (S.vtx cz)).filter (S.missed cz)).card + G.card :=
    (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  have hsplit := card_filter_add_card_filter_not (s := G) (fun u => S.R ω (m+1) u)
  have hpass' : (G.filter (fun u => S.R ω (m+1) u)).card ≤
      ((S.C cz).filter (fun u => S.short ω u ∧ S.R ω (m+1) u)).card :=
    card_le_card (fun u hu => by
      rw [hG, mem_filter, mem_filter] at hu
      rw [mem_filter]
      exact ⟨hu.1.1, hu.1.2.1, hu.2⟩)
  have htarget : (G.filter (fun u => ¬ S.R ω (m+1) u)).card ≤
      ((S.toLevels.C cz).filter (fun u => S.short ω u ∧
        ¬ S.toLevels.T ω (m+1) u ∧ ¬ S.toLevels.R ω (m+1) u)).card :=
    card_le_card (fun u hu => by
      rw [hG, mem_filter, mem_filter] at hu
      rw [mem_filter]
      exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hu.2⟩)
  have hPc : (S.D0 : ℝ) ≤ ((S.N (S.vtx cz)).filter (terminal S.N (S.T0 ω) S.D0 m)).card := by
    exact_mod_cast hP.2
  have r1 : (((S.N (S.vtx cz)).filter (terminal S.N (S.T0 ω) S.D0 m)).card : ℝ) ≤
      ((S.N (S.vtx cz)).filter (S.missed cz)).card + G.card := by
    exact_mod_cast hc1
  have r2 : ((G.filter (fun u => S.R ω (m+1) u)).card : ℝ) +
      (G.filter (fun u => ¬ S.R ω (m+1) u)).card = G.card := by exact_mod_cast hsplit
  have r3 : ((G.filter (fun u => S.R ω (m+1) u)).card : ℝ) ≤
      ((S.C cz).filter (fun u => S.short ω u ∧ S.R ω (m+1) u)).card := by exact_mod_cast hpass'
  have r4 : ((G.filter (fun u => ¬ S.R ω (m+1) u)).card : ℝ) ≤
      ((S.toLevels.C cz).filter (fun u => S.short ω u ∧
        ¬ S.toLevels.T ω (m+1) u ∧ ¬ S.toLevels.R ω (m+1) u)).card := by exact_mod_cast htarget
  linarith

/-- An integer below `⌈x⌉` is below `x`. -/
lemma lt_ceil_le (x : ℝ) : ∀ n : ℕ, (n:ℝ) < (⌈x⌉₊ : ℝ) → (n:ℝ) ≤ x :=
  fun n h => (Nat.lt_ceil.mp (by exact_mod_cast h)).le

/-- `h_0 = ⌈D_0/4⌉ ≤ D_0/4 + 1`. -/
lemma h0_le (S : Setup Ω V D) : (⌈(S.D0 : ℝ) / 4⌉₊ : ℝ) ≤ S.D0 / 4 + 1 :=
  (Nat.ceil_lt_add_one (by have := S.D0_pos_real; positivity)).le

/-- `hfail` with `h_0 = ⌈D_0/4⌉`. -/
theorem hfail_ceil (ω : Ω) (m : ℕ) (z : V) (cz : D) (hcz : S.vtx cz = z)
    (hcov : (((S.N z).filter (S.missed cz)).card : ℝ) ≤ S.D0 / 4)
    (hP : P S.N (S.T0 ω) S.D0 m z)
    (hA : ¬ S.toLevels.A m ω S.short (⌈(S.D0 : ℝ) / 4⌉₊ : ℝ) cz) :
    (S.D0 : ℝ) / 2 ≤ (((S.toLevels.C cz).filter (fun u => S.short ω u ∧
      ¬ S.toLevels.T ω (m+1) u ∧ ¬ S.toLevels.R ω (m+1) u)).card : ℝ) :=
  S.hfail ω m _ (lt_ceil_le _) z cz hcz hcov hP hA

/-- The weighted adjacency of the state `ω`. -/
def Lk (m : ℕ) (β : ℝ) (ω : Ω) : V → V → ℝ :=
  Lw S.N (inT S.N (S.T0 ω) S.D0 m) S.D0 β

/-- `Levels.centre_green_rare` for the sweep: `hPT`, `hleak` (`ε = 3/8`), `hsend`, `hfail` and
the branching bound are discharged.  Remaining inputs: `x ∈ T` on `J`, the resolvent `Rz` of
`Lk` with normalised rows `mw` on `J`, the experiments with one-step rare bounds `hp`, and the
weight comparison `hcomp`. -/
theorem centre_green_rare [Fintype Ω] [Fintype D] (m : ℕ) (β d : ℝ) (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1) (hβd : 64 * β * d ≤ 3 * S.D0) (hd : 0 ≤ d)
    (hdeg : ∀ w, ((S.N w).card : ℝ) ≤ d)
    (ctr : V → D) (hctr : ∀ z, S.vtx (ctr z) = z)
    (hcov : ∀ z, (((S.N z).filter (S.missed (ctr z))).card : ℝ) ≤
      S.D0 / 4)
    (J : Ω → Prop) (x : V) (hx : ∀ ω, J ω → inT S.N (S.T0 ω) S.D0 m x)
    (Rz : Ω → V → V → ℝ) (hR : ∀ ω, J ω → ∀ u v, 0 ≤ Rz ω u v)
    (hRL : ∀ ω, J ω → ∀ u v, Rz ω u v = (if u = v then 1 else 0) +
      ∑ w, Rz ω u w * S.Lk m β ω w v)
    (mw : V → Ω → ℝ) (hm : ∀ z ω, 0 ≤ mw z ω) (hrow : ∀ ω, ∑ z, mw z ω ≤ 1)
    (hmJ : ∀ ω, J ω → ∀ z, mw z ω = Rz ω x z / ∑ y, Rz ω x y)
    (X : V → Option (Fin m × D) → Rare44.Experiment Ω) (p : ℝ) (hp0 : 0 ≤ p)
    (hp : ∀ z a ω, (X z a).hit (fun ω' => S.toLevels.centreEv m ω' S.short
      (⌈(S.D0 : ℝ) / 4⌉₊ : ℝ) (ctr z) a) ω ≤ p)
    (K : ℝ) (hK : 0 ≤ K)
    (hcomp : ∀ z a ω ω', 0 < (X z a).P ω ω' → J ω' → mw z ω' ≤ K * mw z ω) :
    Rare44.mass J ≤ 2 * K * p *
      (1 + 2 * d / S.D0 * ∑ k ∈ range m, (d / (2 * S.D0)) ^ k) * Fintype.card Ω := by
  have hD0r := S.D0_pos_real
  exact S.toLevels.centre_green_rare m S.short (⌈(S.D0 : ℝ) / 4⌉₊ : ℝ) S.D0 hD0r d hd
    (S.card_C_le d hdeg) ctr J x (S.Lk m β) Rz
    (fun ω => inT S.N (S.T0 ω) S.D0 m) (fun ω => P S.N (S.T0 ω) S.D0 m) (3/8) (by norm_num)
    hR (fun ω _ => Lw_nonneg S.N _ hD0r.le hβ) hRL (fun ω _ z hz => hz.1)
    (fun ω _ w => (leak S.N _ d hD0r hβ hβ1 hdeg w).trans (leak_le hD0r hβd))
    (fun ω _ z hz hP => row_lower S.N _ hD0r hβ z hz
      (by exact_mod_cast (boundary S.N (S.T0 ω) S.D0 m z hz hP).le))
    hx mw hm hrow hmJ
    (fun ω _ z hP hA => S.hfail_ceil ω m z (ctr z) (hctr z) (hcov z) hP hA)
    X p hp0 hp K hK hcomp

end Setup
end Boundary44

#print axioms Boundary44.boundary
#print axioms Boundary44.row_lower
#print axioms Boundary44.leak
#print axioms Boundary44.beta_exists
#print axioms Boundary44.mass_half
#print axioms Boundary44.Setup.few
#print axioms Boundary44.Setup.toLevels
#print axioms Boundary44.Setup.hfail
#print axioms Boundary44.Setup.hfail_ceil
#print axioms Boundary44.Setup.h0_le
#print axioms Boundary44.Setup.centre_green_rare
