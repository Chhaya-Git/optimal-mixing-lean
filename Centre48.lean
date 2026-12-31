module
public import Transfer48
public import Terminal48
public import Stationary45

@[expose] public section

/-! Construct the weights and the tests from the graph, for a squared
field. The estimate keeps the weighted empirical term as an explicit sum. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open Frame45 Rec45 Resolve45 Spectral45 Stationary45
open Redraw48 Terminal48
namespace Centre48
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
  {ℓ K : ℝ} (H : Frame G L ℓ K) (x : V)

abbrev Index (V : Type*) := Option (Fin 4 × V × V)
def Z (s : LState G L) := (solve H s).choose
def m (z : V) (s : LState G L) : ℝ := Z H s x z / ∑ y, Z H s x y
def coef (z : V) : Index V → ℝ :=
  (setup H x).toLevels.centreCoef 4 (Size45.D ℓ) (z,z)
def ev (z : V) (a : Index V) (s : LState G L) : Prop :=
  (setup H x).toLevels.centreEv 4 s (setup H x).short
    (⌈((Size45.D ℓ):ℝ) / 4⌉₊ : ℝ) (z,z) a
def J (G : Network V) (L : V → Finset C) (ℓ : ℝ) (x : V) (s : LState G L) : Prop :=
  ¬ many G L ℓ s ∧ Centre45.region G L ℓ x s
def limit (ℓ : ℝ) : ℝ :=
  1 + 2 * exp ℓ / Size45.D ℓ * ∑ k ∈ range 4, (exp ℓ / (2 * (Size45.D ℓ:ℝ))) ^ k

theorem nn (s : LState G L) : ∀ i j, 0 ≤ Z H s i j := (solve H s).choose_spec.1
theorem nn_m (z : V) (s : LState G L) : 0 ≤ m H x z s :=
  div_nonneg (nn H s x z) (sum_nonneg fun y _ => nn H s x y)
theorem row (s : LState G L) : ∑ z, m H x z s ≤ 1 := by
  simp only [m, ← sum_div]
  by_cases h : (∑ y, Z H s x y) = 0
  · rw [h]; norm_num
  · rw [div_self h]

theorem nn_coef (z : V) (a : Index V) : 0 ≤ coef H x z a :=
  (setup H x).toLevels.centreCoef_nonneg 4 _ (setup H x).D0_pos_real (z,z) a

theorem coef_sum (z : V) : ∑ a, coef H x z a ≤ limit ℓ :=
  (setup H x).toLevels.centre_family_coef 4 _ (setup H x).D0_pos_real
    (exp ℓ) (exp_pos ℓ).le ((setup H x).card_C_le (exp ℓ) H.deg) (z,z)

theorem hit (z : V) (a : Index V) (s : LState G L) :
    (centreDraw G L ℓ x z a).hit (ev H x z a) s ≤ exp (-(2*b ℓ)) := by
  rw [b_twice]
  exact centre_hit H x z a s

variable (hn : exp ℓ ^ 6 ≤ Fintype.card V)
  (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include hn hb he

theorem res (t : LState G L) (ht : ¬ many G L ℓ t) :
    Resolvent (kernel G L ℓ t) (Z H t) :=
  (solve H t).choose_spec.2 (safe H hn hb he t
    ((le_of_not_gt ht).trans (le_add_of_nonneg_right (by positivity))))

theorem sensitivity (z : V) (a : Index V) (s t : LState G L)
    (hp : 0 < (centreDraw G L ℓ x z a).P s t) (ht : J G L ℓ x t) :
    m H x z t ≤ exp ℓ ^ 350 * m H x z s := by
  obtain ⟨hd,hD,hDd,_⟩ := constants H.min
  obtain ⟨u,hu⟩ := Locality45.edit x z a s t hp
  have rs : Resolvent (kernel G L ℓ s) (Z H s) :=
    (solve H s).choose_spec.2 (safe H hn hb he s
      ((Volume45.prior H x z a s t hp).trans (add_le_add_left (le_of_not_gt ht.1) _)))
  have rt := res H hn hb he t ht.1
  exact Compare45.compare G.nb (fun y => Centre45.region G L ℓ y s)
    (fun y => Centre45.region G L ℓ y t) (Locality45.reach G 8 u) (exp ℓ) (Size45.D ℓ)
    hd hD hu (Z H s) (Z H t) rs.nn rt.nn rs.upper rt.upper
    (Path45.lower G _ _ _ hd hD hDd _ rs.nn rs.left rs.right u)
    (Path45.lower G _ _ _ hd hD hDd _ rt.nn rt.left rt.right u)
    rs.left rs.right rt.left rt.right rs.sym rt.sym x z

theorem cover (s : LState G L) (hs : J G L ℓ x s) :
    1/2 ≤ ∑ z, ∑ a, coef H x z a * m H x z s * ind (ev H x z a s) := by
  let St := setup H x
  let P₀ := Boundary44.P G.nb (Frame45.short L ℓ s) (Size45.D ℓ) 4
  have rs := res H hn hb he s hs.1
  obtain ⟨_,_,_,hβ,hβd⟩ := constants H.min
  have hmass : 1/2 ≤ ∑ z ∈ univ.filter P₀, m H x z s :=
    Boundary44.mass_half G.nb (Frame45.short L ℓ s) (Size45.D ℓ) 4 St.D0_pos
      ((exp ℓ ^ 3)⁻¹) (exp ℓ) (by positivity) hβ hβd H.deg (Z H s)
      rs.nn rs.right x hs.2
  apply maj_of_centre P₀ (coef H x) (nn_coef H x) (fun z a => ev H x z a s)
    (fun z => m H x z s) (fun z => nn_m H x z s) (1/2) hmass
  intro z hz
  have h := St.toLevels.centre_family 4 s St.short (P₀ z) (⌈(St.D0:ℝ) / 4⌉₊ : ℝ)
    _ St.D0_pos_real (z,z) (St.hfail_ceil s 4 z (z,z) rfl (Centre45.coverage H x z))
  rw [ind_pos hz] at h
  exact h

def error (F : LState G L → ℝ) (N : Finset V) (W : V → ℝ) : ℝ :=
  2 * ∑ z, ∑ a, coef H x z a *
    (if z ∈ N then W z * (exp (-b ℓ) / b ℓ * normSq F +
      condEnt (centreDraw G L ℓ x z a) F / b ℓ)
     else change (centreDraw G L ℓ x z a) (tag (J G L ℓ x) (ev H x z a) (m H x z)) F)

theorem bound (F : LState G L → ℝ) (N : Finset V) (W : V → ℝ)
    (hW : ∀ z ∈ N, 0 ≤ W z)
    (henv : ∀ z ∈ N, ∀ s, J G L ℓ x s → m H x z s ≤ W z) :
    part F (J G L ℓ x) ≤
      Centre45.price ℓ (exp ℓ ^ 350) * normSq F + error H x F N W := by
  have hlim : 0 ≤ limit ℓ := by unfold limit; positivity
  have h := Redraw48.centres F (J G L ℓ x) (coef H x) (nn_coef H x) (ev H x) (m H x)
    (nn_m H x) (row H x) (centreDraw G L ℓ x) (b_pos H.pos) (hit H x)
    (by positivity : 0 ≤ exp ℓ ^ 350) (sensitivity H x hn hb he)
    hlim (coef_sum H x) (cover H x hn hb he) N W hW henv
  rw [b_twice] at h
  exact h

end Centre48
#print axioms Centre48.cover
#print axioms Centre48.bound
