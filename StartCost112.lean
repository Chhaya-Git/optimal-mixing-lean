module
public import Omitted112
public import SubBudget111
public import FactorSubset111

@[expose] public section

/-! Initial comparison on subsets using a smaller uniform alphabet. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {ℓ r : ℝ} {a : Cell q} {t : Cell q → ℝ} {I J : Finset (Fin q)}

def retained112 (a : Fin q) (p : Fin q → ℝ) :=
  (univ.erase a).filter (fun i => |((q:ℝ)-1)*p i-1| ≤ tol q)

theorem retained_sub112 (a : Fin q) (p : Fin q → ℝ) :
    retained112 a p ⊆ univ.erase a := filter_subset _ _

theorem retained_good112 (a : Fin q) (p : Fin q → ℝ) :
    ∀ i ∈ retained112 a p, |((q:ℝ)-1)*p i-1| ≤ tol q :=
  fun _ hi => (mem_filter.mp hi).2

theorem retained_bad112 (a : Fin q) (p : Fin q → ℝ) :
    ∀ i ≠ a, i ∉ retained112 a p → tol q ≤ |((q:ℝ)-1)*p i-1| := by
  intro i hi hb
  by_contra! h
  exact hb (mem_filter.mpr ⟨mem_erase.mpr ⟨hi,mem_univ _⟩,h.le⟩)

theorem Scale.retain_deck112 (H : Scale d q ℓ r) {p : Fin q → ℝ} (hp : Law p) (i : Fin q) :
    let k := max 1 (retained112 i p).card
    log (Draw84.p d k) - log (Draw84.p d (q-1)) ≤
      tol q/2 * lineCost111 ((q:ℝ)-1) i p := by
  intro k
  have hq : 2 ≤ q := by
    have ha : (2:ℝ) ≤ q := by linarith only [H.many]
    exact_mod_cast ha
  have hk : k ≤ q-1 := by
    have hc := card_le_card (retained_sub112 i p)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hc
    exact max_le (by omega) hc
  have h₁ := H.deck112 (show 1 ≤ k from le_max_left _ _) hk (Nat.sub_le q 1)
  obtain ⟨ht,hu,_⟩ := H.tol_bounds
  have h₂ := omitted112 hp (show 0 ≤ (q:ℝ)-1 by linarith only [H.many]) ht hu
    (retained_sub112 i p) (retained_bad112 i p)
  have h₃ := mul_le_mul_of_nonneg_right h₂ ht.le
  have hm : 0 ≤ lineCost111 ((q:ℝ)-1) i p := sum_nonneg fun _ _ => sq_nonneg _
  dsimp only [k] at h₁
  linarith only [h₁,h₃,mul_nonneg ht.le hm]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.retain_deck112
