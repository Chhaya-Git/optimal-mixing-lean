module
public import MarkBound106
public import List49

@[expose] public section

/-! Weighted short-list test with a single terminal experiment, one
centre event, and the cutoff scale K decoupled from the degree scale ℓ. -/

namespace HighListSolve106
open PaperB Independent44 Resolve45

theorem solve {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {L : V → Finset C} {ℓ K : ℝ} (H : High105.Frame G L ℓ K) (s : LState G L) :
    ∃ Z : V → V → ℝ, (∀ u v, 0 ≤ Z u v) ∧ (High105.Test G L ℓ K s → Resolvent (High105.kernel G L ℓ K s) Z) := by
  by_cases hs : High105.Test G L ℓ K s
  · obtain ⟨Z,hz⟩ := High105.solve H s hs
    exact ⟨Z,hz.nn,fun _ => ⟨hz.nn,hz.upper,hz.sym,hz.left,hz.right⟩⟩
  · exact ⟨fun _ _ => 0,fun _ _ => le_rfl,fun h => (hs h).elim⟩

end HighListSolve106

/-! Construct the weights and the tests from the graph, for a squared
field. The estimate keeps the weighted empirical term as an explicit sum. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open Resolve45 Spectral45
open High105 (setup centreDraw)
open Redraw48 Terminal48
namespace HighListCentre106
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
  {ℓ K : ℝ} (H : High105.Frame G L ℓ K) (x : V)

abbrev Index (V : Type*) := Option (Fin 0 × V × V)
def J (G : Network V) (L : V → Finset C) (ℓ K : ℝ) (x : V) (s : LState G L) : Prop :=
  ¬High105.exceptional G L ℓ K s ∧ High105.region G L ℓ K x s

def Z (s : LState G L) := (HighListSolve106.solve H s).choose
def m (z : V) (s : LState G L) : ℝ := Z H s x z / ∑ y, Z H s x y
def coef (z : V) : Index V → ℝ :=
  (setup H x).toLevels.centreCoef 0 (Size45.D ℓ) (z,z)
def ev (z : V) (a : Index V) (s : LState G L) : Prop :=
  (setup H x).toLevels.centreEv 0 s (setup H x).short
    (⌈((Size45.D ℓ):ℝ) / 4⌉₊ : ℝ) (z,z) a
theorem nn (s : LState G L) : ∀ i j, 0 ≤ Z H s i j := (HighListSolve106.solve H s).choose_spec.1
theorem nn_m (z : V) (s : LState G L) : 0 ≤ m H x z s :=
  div_nonneg (nn H s x z) (sum_nonneg fun y _ => nn H s x y)
theorem row (s : LState G L) : ∑ z, m H x z s ≤ 1 := by
  simp only [m, ← sum_div]
  by_cases h : (∑ y, Z H s x y) = 0
  · rw [h]; norm_num
  · rw [div_self h]

theorem nn_coef (z : V) (a : Index V) : 0 ≤ coef H x z a :=
  (setup H x).toLevels.centreCoef_nonneg 0 _ (setup H x).D0_pos_real (z,z) a

theorem coef_eq (z : V) (a : Index V) : coef H x z a = 1 := by
  rcases a with _ | ⟨j,_⟩
  · rfl
  · exact Fin.elim0 j

theorem coef_sum (z : V) : ∑ a, coef H x z a ≤ 1 := by
  have h := (setup H x).toLevels.centre_family_coef 0 _ (setup H x).D0_pos_real
    (exp ℓ) (exp_pos ℓ).le ((setup H x).card_C_le (exp ℓ) H.deg) (z,z)
  simp only [range_zero,sum_empty,mul_zero,add_zero] at h
  exact h

theorem hit (z : V) (a : Index V) (s : LState G L) :
    (centreDraw G L K x z a).hit (ev H x z a) s ≤ exp (-(2*b ℓ)) := by
  rw [b_twice]
  exact High105.centre H x z a s

variable (hn : exp ℓ ^ 6 ≤ Fintype.card V)
  (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include hn hb he

theorem res (t : LState G L) (ht : ¬ High105.exceptional G L ℓ K t) :
    Resolvent (High105.kernel G L ℓ K t) (Z H t) :=
  (HighListSolve106.solve H t).choose_spec.2 (High105.safe_near H hn hb he t
    ((le_of_not_gt ht).trans (le_add_of_nonneg_right (by positivity))))

theorem sensitivity (z : V) (a : Index V) (s t : LState G L)
    (hp : 0 < (centreDraw G L K x z a).P s t) (ht : J G L ℓ K x t) :
    m H x z t ≤ exp ℓ ^ 350 * m H x z s := by
  obtain ⟨hd,hD,hDd,_⟩ := constants H.min
  have hu : ∀ y, ¬ Locality45.reach G 8 z y →
      (High105.region G L ℓ K y s ↔ High105.region G L ℓ K y t) :=
    fun y hy => High105.local_edit x z a s t hp y
      (fun hh => hy (Locality45.mono (by decide : 4 ≤ 8) hh))
  have rs : Resolvent (High105.kernel G L ℓ K s) (Z H s) :=
    (HighListSolve106.solve H s).choose_spec.2 (High105.safe_near H hn hb he s
      ((High105.prior H x z a s t hp).trans (add_le_add_left (le_of_not_gt ht.1) _)))
  have rt := res H hn hb he t ht.1
  exact Compare45.compare G.nb (fun y => High105.region G L ℓ K y s)
    (fun y => High105.region G L ℓ K y t) (Locality45.reach G 8 z) (exp ℓ) (Size45.D ℓ)
    hd hD hu (Z H s) (Z H t) rs.nn rt.nn rs.upper rt.upper
    (Path45.lower G _ _ _ hd hD hDd _ rs.nn rs.left rs.right z)
    (Path45.lower G _ _ _ hd hD hDd _ rt.nn rt.left rt.right z)
    rs.left rs.right rt.left rt.right rs.sym rt.sym x z

theorem cover (s : LState G L) (hs : J G L ℓ K x s) :
    1/2 ≤ ∑ z, ∑ a, coef H x z a * m H x z s * ind (ev H x z a s) := by
  let St := setup H x
  let P₀ := Boundary44.P G.nb (Frame45.short L K s) (Size45.D ℓ) 0
  have rs := res H hn hb he s hs.1
  obtain ⟨_,_,_,hβ,hβd⟩ := constants H.min
  have hmass : 1/2 ≤ ∑ z ∈ univ.filter P₀, m H x z s :=
    Boundary44.mass_half G.nb (Frame45.short L K s) (Size45.D ℓ) 0 St.D0_pos
      ((exp ℓ ^ 3)⁻¹) (exp ℓ) (by positivity) hβ hβd H.deg (Z H s)
      rs.nn rs.right x hs.2
  apply maj_of_centre P₀ (coef H x) (nn_coef H x) (fun z a => ev H x z a s)
    (fun z => m H x z s) (fun z => nn_m H x z s) (1/2) hmass
  intro z hz
  have h := St.toLevels.centre_family 0 s St.short (P₀ z) (⌈(St.D0:ℝ) / 4⌉₊ : ℝ)
    _ St.D0_pos_real (z,z) (St.hfail_ceil s 0 z (z,z) rfl (High105.coverage H x z))
  rw [ind_pos hz] at h
  exact h

def error (F : LState G L → ℝ) (N : Finset V) (W : V → ℝ) : ℝ :=
  2 * ∑ z, ∑ a, coef H x z a *
    (if z ∈ N then W z * (exp (-b ℓ) / b ℓ * normSq F +
      condEnt (centreDraw G L K x z a) F / b ℓ)
     else change (centreDraw G L K x z a) (tag (J G L ℓ K x) (ev H x z a) (m H x z)) F)

theorem bound (F : LState G L → ℝ) (N : Finset V) (W : V → ℝ)
    (hW : ∀ z ∈ N, 0 ≤ W z)
    (henv : ∀ z ∈ N, ∀ s, J G L ℓ K x s → m H x z s ≤ W z) :
    part F (J G L ℓ K x) ≤
      Centre45.price ℓ (exp ℓ ^ 350) * normSq F + error H x F N W := by
  have hlim : (0:ℝ) ≤ 1 := zero_le_one
  have h := Redraw48.centres F (J G L ℓ K x) (coef H x) (nn_coef H x) (ev H x) (m H x)
    (nn_m H x) (row H x) (centreDraw G L K x) (b_pos H.pos) (hit H x)
    (by positivity : 0 ≤ exp ℓ ^ 350) (sensitivity H x hn hb he)
    hlim (coef_sum H x) (cover H x hn hb he) N W hW henv
  rw [b_twice,mul_one] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (normSq_nn F)) le_rfl)
  unfold Centre45.price
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

end HighListCentre106
end


#print axioms HighListCentre106.res
#print axioms HighListCentre106.sensitivity
#print axioms HighListCentre106.cover
#print axioms HighListCentre106.bound

/-! Outside the exceptional set and the region, a short list already
passes the terminal test, so there is no sum over walks. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44 Redraw48 Spectral45
open HighListCentre106 (J)
namespace HighListSweep106
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
  {ℓ K : ℝ} (H : High105.Frame G L ℓ K) (x : V)
include H

theorem split (F : LState G L → ℝ) :
    part F (fun s => Frame45.short L K s x) ≤ part F (High105.exceptional G L ℓ K) +
      part F (Terminal48.passEvent G L K x) + part F (J G L ℓ K x) := by
  simp only [part, ← sum_add_distrib, ← mul_add]
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h₁ := ind_nonneg (High105.exceptional G L ℓ K s)
  have h₂ := ind_nonneg (Terminal48.passEvent G L K x s)
  have h₃ := ind_nonneg (J G L ℓ K x s)
  by_cases h : Frame45.short L K s x
  · rw [ind_pos h]
    by_cases ht : High105.exceptional G L ℓ K s
    · rw [ind_pos ht]; linarith
    by_cases hR : High105.region G L ℓ K x s
    · rw [ind_pos (show J G L ℓ K x s from ⟨ht,hR⟩)]; linarith
    · have hh : Terminal48.passEvent G L K x s :=
        ⟨h, High105.root H s x x x (fun hr => hR ⟨1,le_rfl,le_rfl,hr⟩)⟩
      rw [ind_pos hh]; linarith
  · rw [ind_neg h]; linarith

theorem weighted (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
    (F : LState G L → ℝ) (N : Finset V) (W : V → ℝ)
    (hW : ∀ z ∈ N, 0 ≤ W z)
    (henv : ∀ z ∈ N, ∀ s, J G L ℓ K x s → HighListCentre106.m H x z s ≤ W z) :
    part F (fun s => Frame45.short L K s x) ≤
      part F (High105.exceptional G L ℓ K) + (1/32) * normSq F +
      2 * condVar (Terminal48.first G L K x) F +
      HighListCentre106.error H x F N W := by
  have ht := variance_bound F (Terminal48.first G L K x) (Terminal48.passEvent G L K x)
    (exp_pos (-K / 10^6)).le (Terminal45.end_hit x)
  have hc := HighListCentre106.bound H x hn hb he F N W hW henv
  have hp : 2 * exp (-K / 10^6) ≤ Terminal48.price ℓ := by
    unfold Terminal48.price
    have h := Terminal48.b_pos H.pos
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [H.scale,H.min]))
      (by norm_num : (0:ℝ) ≤ 2)).trans (le_add_of_nonneg_right (by positivity))
  have hs := mul_le_mul_of_nonneg_right
    ((add_le_add hp le_rfl).trans (Sweep48.small H.min)) (normSq_nn F)
  linarith only [split H x F,ht,hc,hs]

end HighListSweep106
end

#print axioms HighListSweep106.weighted
