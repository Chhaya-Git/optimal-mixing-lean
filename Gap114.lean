module
public import Compact114
public import ProductPhi114

@[expose] public section

/-! From strict uniqueness on a slice to a positive uniform gap off
an arbitrary open neighbourhood, with a fixed tolerance on the slice. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


theorem compact_gap114 {X : Type} [TopologicalSpace X] {K U : Set X}
    {f g : X → ℝ} {C : ℝ} (hk : IsCompact K) (hu : IsOpen U)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ Z ∈ K, Z ∉ U → g Z ≤ 0 → f Z < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z ∈ K, Z ∉ U → g Z < δ → f Z ≤ C - δ := by
  by_cases hn : (K \ U).Nonempty
  · let m (Z : X) := max (C - f Z) (g Z)
    have hm : Continuous m := (continuous_const.sub hf).max hg
    obtain ⟨Y,hY,hy⟩ := (hk.diff hu).exists_isMinOn hn hm.continuousOn
    have hp : 0 < m Y := by
      rcases lt_or_ge 0 (g Y) with he|he
      · exact he.trans_le (le_max_right _ _)
      exact (sub_pos.mpr (h Y hY.1 hY.2 he)).trans_le (le_max_left _ _)
    refine ⟨m Y,hp,fun Z hZ huZ hgZ => ?_⟩
    have hmZ : m Y ≤ max (C - f Z) (g Z) := hy (show Z ∈ K \ U from ⟨hZ,huZ⟩)
    exact le_sub_comm.mp ((le_max_iff.mp hmZ).resolve_right hgZ.not_ge)
  exact ⟨1,one_pos,fun Z hZ huZ _ => (hn ⟨Z,hZ,huZ⟩).elim⟩

def dev114 (x : Fin q → Fin q → ℝ) :=
  (∑ i, |(∑ j, x i j) - 1/(q:ℝ)|) + ∑ j, |(∑ i, x i j) - 1/(q:ℝ)|

theorem profile114 {Z : Data114 d q} (hz : Z ∈ feasible114 d q)
    (hq : 3 ≤ q) (hd : 0 < d) (h : dev114 Z.1 ≤ 0) :
    Profile Z.1 Z.2 := by
  have hrow (i : Fin q) : ∑ j, Z.1 i j = 1/(q:ℝ) := by
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    refine le_trans (single_le_sum (f:=fun i => |(∑ j, Z.1 i j) - 1/(q:ℝ)|)
      (fun _ _ => abs_nonneg _) (mem_univ i)) ?_
    exact (le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _))).trans h
  have hcol (j : Fin q) : ∑ i, Z.1 i j = 1/(q:ℝ) := by
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    refine le_trans (single_le_sum (f:=fun j => |(∑ i, Z.1 i j) - 1/(q:ℝ)|)
      (fun _ _ => abs_nonneg _) (mem_univ j)) ?_
    exact (le_add_of_nonneg_left (sum_nonneg (fun _ _ => abs_nonneg _))).trans h
  refine ⟨⟨hq,hz.1.1.1,hrow,hcol⟩,hd,?_,?_,hz.2.2.2.2⟩
  · intro a ha
    exact ⟨hz.1.1.2 a,mul_left_cancel₀ ha.ne' ((hz.2.2.1 a).trans (mul_one _).symm)⟩
  · intro a ha z hp
    by_contra hn
    exact (mul_pos ha hp).ne' (hz.2.2.2.1 a z hn)

theorem Independent.data114 (h : Independent x P) :
    (x,P) = ((flat114 q,productWord114 d) : Data114 d q) :=
  Prod.ext (funext fun i => funext fun j => h.1 i j)
    (funext fun a => funext fun z => h.2.2 a z)

theorem pair_gap114 (hq : 3 ≤ q) (hd : 0 < d) (hl : 10^36 ≤ log (d:ℝ))
    (hb : |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10)
    (hs : exp (-(log (d:ℝ))^2/10) ≤ Draw84.rate d q)
    {U : Set (Data114 d q)} (hu : IsOpen U)
    (hc : (flat114 q,productWord114 d) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z ∈ feasible114 d q, Z ∉ U → dev114 Z.1 < δ →
      phi Z.1 Z.2 ≤ 2*Draw84.rate d q - δ := by
  apply compact_gap114 (g:=fun Z => dev114 Z.1) feasible_compact114 hu phi_cont114
  · unfold dev114
    fun_prop
  intro Z hz ho he
  apply (profile114 hz hq hd he).strict113 hl hb hs
  intro hi
  have e : Z = (flat114 q,productWord114 d) := hi.data114
  exact ho (e.symm ▸ hc)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.compact_gap114
#print axioms PaperB.Overlap107.profile114
#print axioms PaperB.Overlap107.Independent.data114
#print axioms PaperB.Overlap107.pair_gap114
