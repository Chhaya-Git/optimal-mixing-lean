module
public import ListRate106
public import ListRoot106
public import Stage105

@[expose] public section

/-! Pointwise comparison of the actual terminal multiplier at a distant
centre with a quantity depending only on the restored colouring. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Spectral45 Stationary45
open Resolve45 (Resolvent)
open Boundary44 Locality45 Redraw48 Rare44
namespace HighListWitness106
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L L' : V → Finset C}
    {ℓ K : ℝ} {x z : V}

def weight (H' : High105.Frame G L' ℓ K) (t : LState G L') (x z : V) : ℝ :=
  Far48.weight G (Near48.D G ℓ) (Near48.W G ℓ 12)
    (High105.kernel G L' ℓ K t) (HighListCentre106.Z H' t) x z

omit [Fintype C] in
lemma nn (s : LState G L) (i j : V) : 0 ≤ High105.kernel G L ℓ K s i j :=
  Lw_nonneg G.nb _ (Nat.cast_nonneg _) (by positivity) i j

omit [Fintype C] in
lemma supp (s : LState G L) (i j : V) (h : j ∉ G.nb i) :
    High105.kernel G L ℓ K s i j = 0 := by
  simp [High105.kernel, Lw, h]

/-- A change on one marked site and one central block increases the
number of short lists by at most the size of a radius-three ball. -/
def good (ℓ K : ℝ) (s : LState G L) : Prop :=
  mass (Frame45.short L K s) ≤ (Fintype.card V:ℝ)/ℓ^16 + (1+exp ℓ)^3

lemma restored (H : High105.Frame G L ℓ K) (s : LState G L) (t : LState G L')
    (hl : ∀ y, ¬ reach G 1 x y → L y = L' y)
    (hv : ∀ y, y ≠ x → y ∉ Shape45.U G z z x → s.1.val y = t.1.val y)
    (hs : HighListCentre106.J G L ℓ K x s) : good ℓ K t := by
  have hm : mass (Frame45.short L K s) ≤ (Fintype.card V:ℝ)/ℓ^16 := le_of_not_gt hs.1
  unfold good
  rw [mass_eq_card] at hm ⊢
  exact (HighListVolume106.short_count H (x:=x) (z:=z) s t hl hv).trans
    (add_le_add_left hm _)

lemma weight_nn (H' : High105.Frame G L' ℓ K) (t : LState G L') (x z : V) :
    0 ≤ weight H' t x z := by
  have hd := Near48.entry_nn G ℓ
  have hw := Near48.nn G ℓ 12
  have hT := Bridge48.tail_nn (nn (ℓ:=ℓ) (K:=K) t) (HighListCentre106.nn H' t) 13
  exact sum_nonneg fun i _ => mul_nonneg (hw _ _) (sum_nonneg fun u _ =>
    mul_nonneg (hd _ _) (sum_nonneg fun v _ => mul_nonneg (hT _ _)
    (sum_nonneg fun j _ => mul_nonneg (hd _ _) (hw _ _))))

variable (H : High105.Frame G L ℓ K) (H' : High105.Frame G L' ℓ K)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V) (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include hn hb he

theorem compare (far : ¬ reach G 32 x z) (s : LState G L) (t : LState G L')
    (hl : ∀ y, ¬ reach G 1 x y → L y = L' y)
    (hv : ∀ y, y ≠ x → y ∉ Shape45.U G z z x → s.1.val y = t.1.val y)
    (hs : HighListCentre106.J G L ℓ K x s) :
    HighListCentre106.Z H s x z ≤ weight H' t x z := by
  have hr := HighListCentre106.res H hn hb he s hs.1
  have ht := High105.safe_near H' hn hb he t (restored H s t hl hv hs)
  have hy : Resolvent (High105.kernel G L' ℓ K t) (HighListCentre106.Z H' t) :=
    (HighListSolve106.solve H' t).choose_spec.2 ht
  have hw (i j : V) : HighListCentre106.Z H s i j ≤ Near48.W G ℓ 12 i j :=
    Bridge48.entry (nn s) (HighListNear106.compare (K:=K) H.min s) hr (Rate48.nn ℓ)
      (Rate48.half H.min hn) (HighListRate106.contract H hn hb s hs.1) _ i j
  refine Far48.replacement far (nn s) (nn t) (supp s) (supp t) hr hy ?_
    (HighListNear106.compare (K:=K) H.min s) hw
  intro i j hi hj
  have heq := HighListReach106.agree H (x:=x) (z:=z) s t hl hv
  simp only [High105.kernel, Lw, tw, heq i hi, heq j hj]

/-- For every event used with positive coefficient, the bound is the
same for all eligible tests and marked endpoints at fixed x, z and t. -/
theorem multiplier (far : ¬ reach G 32 x z) (a : HighListCentre106.Index V)
    (s : LState G L) (t : LState G L')
    (hl : ∀ y, ¬ reach G 1 x y → L y = L' y)
    (hv : ∀ y, y ≠ x → y ∉ Shape45.U G z z x → s.1.val y = t.1.val y) :
    tag (HighListCentre106.J G L ℓ K x) (HighListCentre106.ev H x z a) (HighListCentre106.m H x z) s ≤
      weight H' t x z := by
  have h0 := weight_nn H' t x z
  by_cases hs : HighListCentre106.J G L ℓ K x s
  · rw [tag, ind_pos hs, one_mul]
    by_cases h : HighListCentre106.ev H x z a s
    · rw [ind_pos h, mul_one]
      have hr := HighListCentre106.res H hn hb he s hs.1
      have h1 : 1 ≤ ∑ y, HighListCentre106.Z H s x y := by
        have hh := hr.left x x
        rw [ite_eq_left rfl] at hh
        refine le_trans ?_ (single_le_sum (f:=fun y => HighListCentre106.Z H s x y)
          (fun y _ => hr.nn x y) (mem_univ x))
        exact hh.symm ▸ le_add_of_nonneg_right (sum_nonneg fun y _ =>
          mul_nonneg (nn s x y) (hr.nn y x))
      exact (div_le_self (hr.nn x z) h1).trans (compare H H' hn hb he far s t hl hv hs)
    · rw [ind_neg h, mul_zero]; exact h0
  · rw [tag, ind_neg hs, zero_mul, zero_mul]; exact h0

end HighListWitness106
end

/-! The restored colouring may have more short lists than the endpoint
of a successful test. Retain the same contraction rate after allowing
the full increase in the count, then truncate the weight elsewhere. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Spectral45 Stationary45
open Resolve45 (Resolvent)
open Boundary44 Locality45 Redraw48 Rare44
namespace HighListRestore106
set_option maxHeartbeats 1600000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L L' : V → Finset C}
    {ℓ K : ℝ} {x z : V}

open HighListWitness106 (good)

def weight (H : High105.Frame G L ℓ K) (s : LState G L) (x z : V) : ℝ :=
  if good ℓ K s then HighListWitness106.weight H s x z else 0

lemma nn (H : High105.Frame G L ℓ K) (s : LState G L) (x z : V) : 0 ≤ weight H s x z :=
  by unfold weight; split_ifs; exact HighListWitness106.weight_nn H s x z; exact le_rfl

variable (H : High105.Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
  (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include H hn hb

theorem contract (s : LState G L) (hs : good ℓ K s) :
    Series48.contraction (High105.kernel G L ℓ K s) (Rate48.rho ℓ) := by
  apply HighListRate106.contract_of_count H hn hb s
  rw [← Rare44.mass_eq_card]
  refine hs.trans (add_le_add ?_ le_rfl)
  have hl := H.pos
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (show 1 ≤ ℓ by linarith only [H.min]) (by decide : 10 ≤ 16))).trans ?_
  exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]) (by positivity)

include he in
theorem multiplier (H' : High105.Frame G L' ℓ K) (far : ¬ reach G 32 x z)
    (a : HighListCentre106.Index V)
    (s : LState G L) (t : LState G L')
    (hl : ∀ y, ¬ reach G 1 x y → L y = L' y)
    (hv : ∀ y, y ≠ x → y ∉ Shape45.U G z z x → s.1.val y = t.1.val y) :
    tag (HighListCentre106.J G L ℓ K x) (HighListCentre106.ev H x z a) (HighListCentre106.m H x z) s ≤
      weight H' t x z := by
  by_cases hs : HighListCentre106.J G L ℓ K x s
  · have ht := HighListWitness106.restored H s t hl hv hs
    rw [weight, ite_eq_left ht]
    exact HighListWitness106.multiplier H H' hn hb he far a s t hl hv
  · rw [tag, ind_neg hs, zero_mul, zero_mul]
    exact nn H' t x z

end HighListRestore106
end

/-! The restored multiplier, followed by a radius-six sum, has a
state-independent Euclidean operator bound. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Series48 Resolve45 Independent44 Frame45 Spectral45
open Near48 (ball W)
namespace HighListOperator106
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K : ℝ}

open Operator49 (budget incidence incidence_norm dsym factor wnorm dnorm bnn mask_sum)

variable (H : High105.Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
  (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include hn hb he

theorem norm (s : LState G L) :
    contraction (Matrix49.prod (HighListRestore106.weight H s) (incidence G 6)) (budget ℓ) := by
  apply Matrix49.compose _ (incidence_norm H.deg 6)
  by_cases hs : HighListWitness106.good ℓ K s
  · have eq : HighListRestore106.weight H s = HighListWitness106.weight H s := by
      funext x z; exact ite_eq_left hs
    rw [eq]
    unfold HighListWitness106.weight
    have sym (x z : V) : W G ℓ 12 x z = W G ℓ 12 z x :=
      congrArg (· + 2 * Rate48.rho ℓ ^ (2*12+2))
        (Matrix49.front_sym (dsym G ℓ) (2*12+2) x z)
    rw [factor G _ _ _ _ sym]
    have hz := (HighListSolve106.solve H s).choose_spec.2 (High105.safe_near H hn hb he s hs)
    exact Matrix49.compose (wnorm H.deg 12 6 (by decide))
      (Matrix49.compose (dnorm H.deg)
        (Matrix49.compose (Matrix49.tail_bound hz (Rate48.nn ℓ) (Rate48.half H.min hn)
          (HighListRestore106.contract H hn hb s hs) 13)
          (Matrix49.compose (dnorm H.deg) (wnorm H.deg 12 12 le_rfl))))
  · intro f
    simp only [HighListRestore106.weight, hs, ite_false, zero_mul, sum_const_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

theorem quadratic (s : LState G L) (h : V → ℝ) :
    (∑ x, h x * ∑ z, HighListRestore106.weight H s x z * ∑ y ∈ ball G 6 z, h y) ≤
      budget ℓ * ∑ x, h x ^ 2 := by
  have hh := Matrix49.quadratic (bnn ℓ) (norm H hn hb he s) h
  simp only [Matrix49.transform, incidence, mask_sum, one_mul] at hh
  exact hh

end HighListOperator106
end

#print axioms HighListWitness106.multiplier
#print axioms HighListRestore106.multiplier
#print axioms HighListOperator106.quadratic
