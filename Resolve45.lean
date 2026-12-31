module
public import Inverse45
public import Compare45
public import Path45
public import Budget45

@[expose] public section

/-! Construct the normalised rows. It suffices that the matrix contracts at
each admissible state, including the possible predecessors of good outputs. -/
noncomputable section
open Real Finset
open scoped Classical
open Rare44 (ind ind_pos ind_neg ind_nonneg)
open PaperB Independent44 Root44 Marked44 Compose44 Clipped44 Bounded44 Window44 Predict44
open Steps44 (v z)
open Loss44 (tol)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Frame45 Centre45 Boundary44
namespace Resolve45

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
  {ℓ K : ℝ}

lemma constants (h : 10^36 ≤ ℓ) :
    2 ≤ exp ℓ ∧ 0 < (Size45.D ℓ : ℝ) ∧ (Size45.D ℓ : ℝ) ≤ exp ℓ ∧
      (exp ℓ ^ 3)⁻¹ ≤ 1 ∧ 64 * (exp ℓ ^ 3)⁻¹ * exp ℓ ≤ 3 * Size45.D ℓ := by
  have hl : 1 ≤ ℓ := by linarith
  have hd : 2 ≤ exp ℓ := by linarith [Real.add_one_le_exp ℓ]
  have hd0 : (16:ℝ) ≤ Size45.D ℓ := by exact_mod_cast Size45.lower h
  have h3 : 1 ≤ ℓ^3 := one_le_pow₀ hl
  have hd3 : 1 ≤ exp ℓ ^ 3 := one_le_pow₀ (by linarith)
  refine ⟨hd, by linarith, ?_, inv_le_one_of_one_le₀ hd3, ?_⟩
  · unfold Size45.D
    exact (Nat.floor_le (by positivity : 0 ≤ exp ℓ / (2 * ℓ^3))).trans
      (div_le_self (exp_pos ℓ).le (by linarith))
  · have ha : 64 * (exp ℓ ^ 3)⁻¹ * exp ℓ ≤ 16 := by
      rw [show 64 * (exp ℓ ^ 3)⁻¹ * exp ℓ = 64 / exp ℓ ^ 2 from by
        field_simp]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

def kernel (G : Network V) (L : V → Finset C) (ℓ : ℝ) (s : LState G L) : V → V → ℝ :=
  Lw G.nb (fun y => region G L ℓ y s) (Size45.D ℓ) ((exp ℓ ^ 3)⁻¹)

def Test (G : Network V) (L : V → Finset C) (ℓ : ℝ) (s : LState G L) : Prop :=
  ∀ f : V → ℝ, 4 * ∑ u, (∑ v, kernel G L ℓ s u v * f v)^2 ≤ ∑ u, (f u)^2

structure Resolvent (M Z : V → V → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ Z x y
  upper : ∀ x y, Z x y ≤ 2
  sym : ∀ x y, Z x y = Z y x
  left : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ z, M x z * Z z y
  right : ∀ x y, Z x y = (if x = y then 1 else 0) + ∑ w, Z x w * M w y

variable (H : Frame G L ℓ K)
include H

theorem solve (s : LState G L) :
    ∃ Z : V → V → ℝ, (∀ u v, 0 ≤ Z u v) ∧ (Test G L ℓ s → Resolvent (kernel G L ℓ s) Z) := by
  by_cases hs : Test G L ℓ s
  · have hnn : ∀ u v, 0 ≤ kernel G L ℓ s u v :=
      Lw_nonneg G.nb _ (constants H.min).2.1.le (by positivity)
    have hsym : ∀ u v, kernel G L ℓ s u v = kernel G L ℓ s v u := by
      intro u v
      unfold kernel Lw
      simp only [G.sym u v, mul_comm (tw _ _ u) (tw _ _ v)]
    obtain ⟨Z,a,b,c,d,e⟩ := Inverse45.exists_green _ hnn hsym hs
    exact ⟨Z,a,fun _ => ⟨a,b,c,d,e⟩⟩
  exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun h => (hs h).elim⟩

theorem rows (x : V) (Emp : LState G L → Prop)
    (he : Rare44.mass Emp ≤ 1/8 * Fintype.card (LState G L))
    (safe : ∀ t, ¬ Emp t → Test G L ℓ t)
    (prior : ∀ z a s t, 0 < (Rec45.centreDraw G L ℓ x z a).P s t →
      ¬ Emp t → Test G L ℓ s) : Nonempty (Rows H x) := by
  obtain ⟨hd,hD,hDd,hβ1,hβd⟩ := constants H.min
  choose R nn res using solve H
  let w : V → LState G L → ℝ := fun z s => R s x z / ∑ y, R s x y
  have nonneg : ∀ z s, 0 ≤ w z s :=
    fun z s => div_nonneg (nn s x z) (sum_nonneg (fun y _ => nn s x y))
  have row : ∀ s, ∑ z, w z s ≤ 1 := by
    intro s
    unfold w
    rw [← sum_div]
    by_cases h : (∑ z, R s x z) = 0
    · rw [h]; norm_num
    · rw [div_self h]
  refine ⟨⟨Emp, 1/8, he, (exp ℓ ^ 3)⁻¹, by positivity, hβ1, hβd, R, fun s _ => nn s,
    fun s h => (res s (safe s h.1)).right, w, nonneg, row, fun _ _ _ => rfl,
    exp ℓ ^ 350, by positivity, ?_, Budget45.ok H.min (by positivity) le_rfl le_rfl⟩⟩
  intro z a s t hp ht
  obtain ⟨u,hu⟩ := Locality45.edit x z a s t hp
  have rs := res s (prior z a s t hp ht.1)
  have rt := res t (safe t ht.1)
  exact Compare45.compare G.nb (fun y => region G L ℓ y s) (fun y => region G L ℓ y t)
    (Locality45.reach G 8 u) (exp ℓ) (Size45.D ℓ) hd hD hu (R s) (R t)
    rs.nn rt.nn rs.upper rt.upper
    (Path45.lower G _ _ _ hd hD hDd _ rs.nn rs.left rs.right u)
    (Path45.lower G _ _ _ hd hD hDd _ rt.nn rt.left rt.right u)
    rs.left rs.right rt.left rt.right rs.sym rt.sym x z

end Resolve45
#print axioms Resolve45.rows
