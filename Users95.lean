module
public import ClassesH50

@[expose] public section

namespace PaperB.Redraw93
open Finset Real EnsembleY50

/-- The exact independent-set constant is four. This finite bound does
not require parity, since an empty ensemble has measure zero. -/
theorem users95 {V : Type*} [Fintype V] {d : ℕ}
    (hd : 1 < d) (hl : 10^36 ≤ log (d:ℝ))
    (hn : (d:ℝ)^6*log d ≤ Fintype.card V) :
    uniform d (fun G : Network V => ¬ ObserveU50.Classes G (log d)) ≤
      (d:ℝ)/Fintype.card V := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hd₀ : (0:ℝ) < d := zero_lt_one.trans hd'
  have hl' : 1 ≤ log (d:ℝ) := by linarith only [hl]
  have hs : (d:ℝ)^6 ≤ Fintype.card V :=
    (le_mul_of_one_le_right (by positivity) hl').trans hn
  have H : ScopeH50.Data (Fintype.card V) d (log d) :=
    ⟨hl,exp_log hd₀,(pow_le_pow_right₀ hd'.le (by decide : 2 ≤ 6)).trans hs⟩
  apply (ClassesH50.classes H).trans
  rw [exp_neg, ← one_div, div_le_div_iff₀ (exp_pos _) H.hn, one_mul]
  apply (div_le_iff₀' hd₀).mp
  have ha : (Fintype.card V:ℝ)/d ≤ ScopeH50.scale (Fintype.card V) d (log d) :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right H.hn.le hl') H.hd.le
  exact (ha.trans H.small).trans
    (by linarith only [add_one_le_exp (ScopeH50.size (Fintype.card V) d (log d))])

/-- Each nonblank colour class of a proper partial colouring is independent.
In particular its size is at most 4 n ℓ / exp ℓ, uniformly in the colouring. -/
theorem colour_users {V C : Type*} [Fintype V] {G : Network V} {ℓ : ℝ}
    (H : ObserveU50.Classes G ℓ) (c : V → C) (blank : C)
    (hc : ∀ y, c y ≠ blank → ∀ z ∈ G.nb y, c z ≠ c y)
    (i : C) (hi : i ≠ blank) :
    ∑ y, Rare44.ind (c y = i) ≤ 4*Fintype.card V*ℓ/exp ℓ := by
  classical
  change Rare44.mass (fun y => c y = i) ≤ ObserveU50.bound V ℓ
  rw [Rare44.mass_eq_card]
  apply H
  intro y hy z hz hz'
  have hcy : c y = i := (mem_filter.mp hy).2
  exact hc y (hcy ▸ hi) z hz ((mem_filter.mp hz').2.trans hcy.symm)

/-- On a subset of the active sites the conclusion also applies to the
blank label, which has no users on the subset. -/
theorem active_users {V C : Type*} [Fintype V] {G : Network V} {ℓ : ℝ}
    (H : ObserveU50.Classes G ℓ) (c : V → C) (blank : C)
    (hc : ∀ y, c y ≠ blank → ∀ z ∈ G.nb y, c z ≠ c y)
    (S : Finset V) (hs : ∀ y ∈ S, c y ≠ blank) (i : C) :
    ∑ y ∈ S, Rare44.ind (c y = i) ≤ 4*Fintype.card V*ℓ/exp ℓ := by
  by_cases hi : i = blank
  · subst i
    rw [sum_eq_zero (fun y hy => Rare44.ind_neg (hs y hy))]
    simpa [ObserveU50.bound] using H ∅ (by simp [Independent44.Indep])
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => Rare44.ind_nonneg _)) (colour_users H c blank hc i hi)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.users95
#print axioms PaperB.Redraw93.colour_users
#print axioms PaperB.Redraw93.active_users
