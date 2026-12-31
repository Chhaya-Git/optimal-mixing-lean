module
public import Proj136

@[expose] public section

/-! Finite approximations determine a unique limit. The truncation of
counts is chosen after the number of cycle lengths is fixed. -/
noncomputable section
namespace PaperB.Overlap107
open Filter

theorem double_limit136 {l : Filter ℕ} [l.NeBot] {X : ℕ → ℝ} {z : ℕ → ℕ → ℝ}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ᶠ n in l, |X n - z k m| < η) :
    ∃ y : ℝ, Tendsto X l (nhds y) ∧ ∀ η : ℝ, 0 < η →
      ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop, |z k m - y| < η := by
  have hc : Cauchy (l.map X) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    obtain ⟨k,hk⟩ := (h (ε/2) (half_pos hε)).exists
    obtain ⟨m,hm⟩ := hk.exists
    refine ⟨{x | |x - z k m| < ε/2},hm,?_⟩
    intro a ha b hb
    rw [Real.dist_eq]
    refine (abs_sub_le a (z k m) b).trans_lt ?_
    rw [abs_sub_comm _ b]
    exact (add_lt_add ha hb).trans_eq (add_halves ε)
  obtain ⟨y,hy⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨y,hy,?_⟩
  intro η hη
  filter_upwards [h (η/2) (half_pos hη)] with k hk
  filter_upwards [hk] with m hm
  obtain ⟨n,hn,hn'⟩ := (hm.and (Metric.tendsto_nhds.mp hy _ (half_pos hη))).exists
  rw [Real.dist_eq] at hn'
  refine (abs_sub_le _ (X n) _).trans_lt ?_
  rw [abs_sub_comm _ (X n)]
  exact (add_lt_add hn hn').trans_eq (add_halves η)

theorem double_unique136 {z : ℕ → ℕ → ℝ} {x y : ℝ}
    (hx : ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop, |z k m - x| < η)
    (hy : ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ᶠ m : ℕ in atTop, |z k m - y| < η) :
    x = y := by
  by_contra h
  have he := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨k,hk,hk'⟩ := ((hx _ he).and (hy _ he)).exists
  obtain ⟨m,hm,hm'⟩ := (hk.and hk').exists
  rw [abs_sub_comm _ x] at hm
  exact (not_lt_of_ge (abs_sub_le x (z k m) y))
    ((add_lt_add hm hm').trans_eq (add_halves _))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.double_limit136
#print axioms PaperB.Overlap107.double_unique136
