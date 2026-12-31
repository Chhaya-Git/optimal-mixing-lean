module
public import TypicalSafe105

@[expose] public section

/-! Restriction to a single level allows us to reuse the old count bound. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Boundary44 Spectral45 Stationary45
namespace HighListRate106
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K : ℝ} (H : High105.Frame G L ℓ K)
include H

theorem count (s : LState G L) (hs : ¬ High105.exceptional G L ℓ K s) :
    ((univ.filter (Frame45.short L K s)).card:ℝ) ≤ 2 * (Fintype.card V:ℝ)/ℓ^10 := by
  rw [← Rare44.mass_eq_card]
  have hl : 1 ≤ ℓ := by linarith only [H.min]
  have hp : 0 < ℓ := by linarith
  refine (le_of_not_gt hs).trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hl (by decide : 10 ≤ 16))).trans ?_)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

theorem contract_of_count (hn : exp ℓ ^ 6 ≤ Fintype.card V) (hb : bilinear G (exp ℓ))
    (s : LState G L) (hs : ((univ.filter (Frame45.short L K s)).card : ℝ) ≤
      2 * (Fintype.card V : ℝ) / ℓ^10 + (1 + exp ℓ)^3) :
    Series48.contraction (High105.kernel G L ℓ K s) (Rate48.rho ℓ) := by
  intro f
  let d := exp ℓ
  let T := fun x => High105.region G L ℓ K x s
  let k := 1000 * Real.sqrt d
  let D := (Size45.D ℓ:ℝ)
  obtain ⟨hd,hD,_⟩ := Resolve45.constants H.min
  have hk : 0 < k := by positivity
  have hbnd : 10^6 * d ≤ k^2 := by
    rw [show k = 1000 * Real.sqrt d by rfl, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hs' : 100 * d * ((univ.filter T).card : ℝ) ≤ k * Fintype.card V := by
    have hsmall : d * ((univ.filter T).card : ℝ) ≤ 500 * Fintype.card V :=
      by
        refine le_trans ?_ (Restore49.small (Frame45.short L K s) H.min hn hb hs)
        refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (exp_pos _).le
        intro v hv
        obtain ⟨hu,j,hj,hj',hm⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hu,j,hj,by omega,hm⟩
    have hd1 : 50 ≤ Real.sqrt d := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      unfold d
      linarith [H.min, Real.add_one_le_exp ℓ]
    have hk1 : 50000 ≤ k := by unfold k; linarith
    linarith only [hsmall, mul_le_mul_of_nonneg_right hk1 (Nat.cast_nonneg (Fintype.card V))]
  let M := Lw G.nb T k ((d^3)⁻¹)
  have hscl (x y : V) : High105.kernel G L ℓ K s x y = (k/D) * M x y := by
    change 8 / D * _ * _ = k/D * (8/k * _ * _)
    field_simp
    unfold T d
    ring
  have hraw : 4 * ∑ x, (∑ y, M x y * f y)^2 ≤ ∑ x, (f x)^2 :=
    Spectral45.contract G T d k hd hk hbnd hs' hb f
  have eq : (k/D)^2 = Rate48.rho ℓ ^ 2 * 4 := by unfold k D d Rate48.rho; ring
  simp_rw [hscl, mul_assoc, ← mul_sum, mul_pow, ← mul_sum, eq]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hraw (sq_nonneg _)

theorem contract (hn : exp ℓ ^ 6 ≤ Fintype.card V) (hb : bilinear G (exp ℓ))
    (s : LState G L) (hs : ¬ High105.exceptional G L ℓ K s) :
    Series48.contraction (High105.kernel G L ℓ K s) (Rate48.rho ℓ) :=
  contract_of_count H hn hb s ((count H s hs).trans (le_add_of_nonneg_right (by positivity)))

end HighListRate106

namespace HighListNear106
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K : ℝ}
open Near48 (D)
omit [Fintype C] in
lemma compare (hl : 10^36 ≤ ℓ) (s : LState G L) (u v : V) :
    High105.kernel G L ℓ K s u v ≤ D G ℓ u v := by
  have hβ : 0 ≤ (exp ℓ ^ 3)⁻¹ := by positivity
  have h1 := (Resolve45.constants hl).2.2.2.1
  let T := fun z => High105.region G L ℓ K z s
  have ht : tw T ((exp ℓ ^ 3)⁻¹) u * tw T ((exp ℓ ^ 3)⁻¹) v ≤ 1 :=
    (mul_le_of_le_one_left (tw_nonneg T hβ v) (tw_le_one T h1 u)).trans (tw_le_one T h1 v)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ht)
    (ite_nonneg' (v ∈ G.nb u))

end HighListNear106
end

/-! Geometry of a centre test with positive coefficient. All changed
sites are within six steps of z. Extra changes to the marked colour
and lists are allowed at x and its neighbours, respectively. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Locality45 Boundary44
open Shape45 Geometry45
namespace HighListReach106
set_option maxHeartbeats 1300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L L' : V → Finset C}
    {ℓ K : ℝ} {x z : V}

open Reach48 (same_level)

omit [Fintype V] in
lemma inside {y : V} (hy : y ∈ U G z z x) : reach G 6 z y :=
  Locality45.mono (by decide : 2 ≤ 6) (sites (u:=z) (p:=z) (x:=x) hy)

theorem agree (_H : High105.Frame G L ℓ K) (s : LState G L) (t : LState G L')
    (hl : ∀ y, ¬ reach G 1 x y → L y = L' y)
    (hv : ∀ y, y ≠ x → y ∉ U G z z x → s.1.val y = t.1.val y)
    (i : V) (hi : Middle.outside (Near48.ball G 6 x) (Near48.ball G 12 z) i) :
    High105.region G L ℓ K i s ↔ High105.region G L' ℓ K i t := by
  have he (j : V) (hx : ¬ reach G 1 x j) (hz : ¬ reach G 7 z j) :
      Frame45.short L K s j ↔ Frame45.short L' K t j := by
    have eq : act L s j = act L' t j := by
      ext c
      simp only [act, mem_filter, hl _ hx]
      refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun h => ?_
      have hy : y ≠ x := fun h' => hx (step ((reach_zero _ _ _).mpr h'.symm) h)
      rw [hv y hy (fun h' => hz (step (inside h') h))]
    unfold Frame45.short
    rw [eq]
  have hx : ¬ reach G 6 x i := fun h => hi.1 (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hz : ¬ reach G 12 z i := fun h => hi.2 (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hi' n (hn : n ≤ 0+1) := same_level _ _ he (2 * Size45.D ℓ) n i
    (fun h => hx (Locality45.mono (by omega) h)) (fun h => hz (Locality45.mono (by omega) h))
  constructor
  · rintro ⟨n,h1,h2,h3⟩
    exact ⟨n,h1,h2,(hi' n h2).mp h3⟩
  · rintro ⟨n,h1,h2,h3⟩
    exact ⟨n,h1,h2,(hi' n h2).mpr h3⟩

end HighListReach106
end

/-! Restoring lists near the marked site and changing any subset of a
centre block can increase the count by at most (d+1)^3. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Locality45 Shape45
namespace HighListVolume106
set_option maxHeartbeats 1400000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L L' : V → Finset C}
    {ℓ K : ℝ} {x z : V}

open Volume48 (union_size)

omit [Fintype V] in
lemma U_size (H : High105.Frame G L ℓ K) (g p x : V) :
    ((U G g p x).card : ℝ) ≤ exp ℓ ^ 2 := by
  have h : ∀ y, ((Y G g y).card : ℝ) ≤ exp ℓ :=
    fun y => (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (H.deg y)
  have hs : ((I G g p x).card : ℝ) ≤ exp ℓ :=
    (Nat.cast_le.mpr (card_le_card (sdiff_subset))).trans (H.deg g)
  rw [sq]
  exact (union_size (I G g p x) _ h).trans
    (mul_le_mul_of_nonneg_right hs (exp_pos _).le)

theorem short_count (H : High105.Frame G L ℓ K)
    (s : LState G L) (t : LState G L')
    (hl : ∀ y, ¬ reach G 1 x y → L y = L' y)
    (hv : ∀ y, y ≠ x → y ∉ U G z z x → s.1.val y = t.1.val y) :
    ((univ.filter (Frame45.short L' K t)).card : ℝ) ≤
      ((univ.filter (Frame45.short L K s)).card : ℝ) + (1 + exp ℓ)^3 := by
  let X := Near48.ball G 1 x
  let A := U G z z x
  let B := A.biUnion G.nb
  let R := univ.filter (Frame45.short L K s)
  have hx : (X.card : ℝ) ≤ 1 + exp ℓ :=
    (Volume45.ball_card _ H.deg x 1).trans_eq (pow_one _)
  have hb : (B.card : ℝ) ≤ exp ℓ ^ 3 :=
    (union_size A G.nb H.deg).trans ((mul_le_mul_of_nonneg_right
      (U_size H z z x) (exp_pos _).le).trans_eq (pow_succ _ 2).symm)
  have incl : univ.filter (Frame45.short L' K t) ⊆ R ∪ X ∪ B := by
    intro v h
    by_cases hB : v ∈ B
    · exact mem_union_right _ hB
    by_cases hX : reach G 1 x v
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hX⟩))
    have eq : act L s v = act L' t v := by
      ext c
      simp only [act, mem_filter, hl _ hX]
      refine and_congr_right fun _ => forall_congr' fun y => forall_congr' fun hy => ?_
      have hy' : y ≠ x := fun e => hX (step ((reach_zero _ _ _).mpr e.symm) hy)
      rw [hv y hy' (fun h' => hB (mem_biUnion.mpr ⟨y,h',(G.sym _ _).mp hy⟩))]
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩))
    unfold Frame45.short; rw [eq]; exact (mem_filter.mp h).2
  have hs : ((univ.filter (Frame45.short L' K t)).card : ℝ) ≤
      ((R.card:ℝ) + X.card) + B.card := by
    exact_mod_cast (card_le_card incl).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  change _ ≤ (R.card:ℝ) + _
  linarith only [hx, hb, hs, exp_pos ℓ, sq_nonneg (exp ℓ)]

end HighListVolume106
end

#print axioms HighListRate106.count
#print axioms HighListRate106.contract_of_count
#print axioms HighListRate106.contract
#print axioms HighListNear106.compare
#print axioms HighListReach106.agree
#print axioms HighListVolume106.short_count
