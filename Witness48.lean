module
public import Volume48

@[expose] public section

/-! Pointwise comparison of the actual terminal multiplier at a distant
centre with a quantity depending only on the restored colouring. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Frame45 Spectral45 Stationary45
open Resolve45 Boundary44 Locality45 Redraw48 Rare44
namespace Witness48
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L L' : V → Finset C}
    {ℓ K : ℝ} {x z : V}

def weight (H' : Frame G L' ℓ K) (t : LState G L') (x z : V) : ℝ :=
  Far48.weight G (Near48.D G ℓ) (Near48.W G ℓ 12)
    (kernel G L' ℓ t) (Centre48.Z H' t) x z

omit [Fintype C] in
lemma nn (s : LState G L) (i j : V) : 0 ≤ kernel G L ℓ s i j :=
  Lw_nonneg G.nb _ (Nat.cast_nonneg _) (by positivity) i j

omit [Fintype C] in
lemma supp (s : LState G L) (i j : V) (h : j ∉ G.nb i) :
    kernel G L ℓ s i j = 0 := by
  simp [kernel, Lw, h]

lemma weight_nn (H' : Frame G L' ℓ K) (t : LState G L') (x z : V) :
    0 ≤ weight H' t x z := by
  have hd := Near48.entry_nn G ℓ
  have hw := Near48.nn G ℓ 12
  have hT := Bridge48.tail_nn (nn (ℓ:=ℓ) t) (Centre48.nn H' t) 13
  exact sum_nonneg fun i _ => mul_nonneg (hw _ _) (sum_nonneg fun u _ =>
    mul_nonneg (hd _ _) (sum_nonneg fun v _ => mul_nonneg (hT _ _)
    (sum_nonneg fun j _ => mul_nonneg (hd _ _) (hw _ _))))

variable (H : Frame G L ℓ K) (H' : Frame G L' ℓ K)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V) (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include hn hb he

theorem compare (far : ¬ reach G 32 x z) (a : Centre48.Index V)
    (hc : 0 < Centre48.coef H x z a) (s : LState G L) (t : LState G L')
    (hl : ∀ y, ¬ reach G 1 x y → L y = L' y)
    (hv : ∀ y, y ≠ x → y ∉ Graph48.block G x z a → s.1.val y = t.1.val y)
    (hs : Centre48.J G L ℓ x s) :
    Centre48.Z H s x z ≤ weight H' t x z := by
  have hr := Centre48.res H hn hb he s hs.1
  have vol := Volume48.short_count H a s t hl hv
  have ht := safe H' hn hb he t
    (vol.trans (add_le_add_left (le_of_not_gt hs.1) _))
  have hy : Resolvent (kernel G L' ℓ t) (Centre48.Z H' t) :=
    (solve H' t).choose_spec.2 ht
  have hw (i j : V) : Centre48.Z H s i j ≤ Near48.W G ℓ 12 i j :=
    Bridge48.entry (nn s) (Near48.compare H.min s) hr (Rate48.nn ℓ)
      (Rate48.half H.min hn) (Rate48.contract H hn hb s hs.1) _ i j
  refine Far48.replacement far (nn s) (nn t) (supp s) (supp t) hr hy ?_
    (Near48.compare H.min s) hw
  intro i j hi hj
  have heq := Reach48.agree H a hc s t hl hv
  simp only [kernel, Lw, tw, heq i hi, heq j hj]

/-- For every event used with positive coefficient, the bound is the
same for all eligible tests and marked endpoints at fixed x, z and t. -/
theorem multiplier (far : ¬ reach G 32 x z) (a : Centre48.Index V)
    (hc : 0 < Centre48.coef H x z a) (s : LState G L) (t : LState G L')
    (hl : ∀ y, ¬ reach G 1 x y → L y = L' y)
    (hv : ∀ y, y ≠ x → y ∉ Graph48.block G x z a → s.1.val y = t.1.val y) :
    tag (Centre48.J G L ℓ x) (Centre48.ev H x z a) (Centre48.m H x z) s ≤
      weight H' t x z := by
  have h0 := weight_nn H' t x z
  by_cases hs : Centre48.J G L ℓ x s
  · rw [tag, ind_pos hs, one_mul]
    by_cases h : Centre48.ev H x z a s
    · rw [ind_pos h, mul_one]
      have hr := Centre48.res H hn hb he s hs.1
      have h1 : 1 ≤ ∑ y, Centre48.Z H s x y := by
        have hh := hr.left x x
        rw [ite_eq_left rfl] at hh
        refine le_trans ?_ (single_le_sum (f:=fun y => Centre48.Z H s x y)
          (fun y _ => hr.nn x y) (mem_univ x))
        exact hh.symm ▸ le_add_of_nonneg_right (sum_nonneg fun y _ =>
          mul_nonneg (nn s x y) (hr.nn y x))
      exact (div_le_self (hr.nn x z) h1).trans (compare H H' hn hb he far a hc s t hl hv hs)
    · rw [ind_neg h, mul_zero]; exact h0
  · rw [tag, ind_neg hs, zero_mul, zero_mul]; exact h0

end Witness48
#print axioms Witness48.compare
#print axioms Witness48.multiplier
