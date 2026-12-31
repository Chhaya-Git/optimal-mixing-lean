module
public import BothPower111
public import Require111

@[expose] public section

/-! Conditioning when the required lines form arbitrary subsets.
The unique missing row and column can be removed from the test. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1400000
variable {q d : ℕ} {a b : Cell q} {t : Cell q → ℝ}
variable {I J A B : Finset (Fin q)}

/-- The requirement that precisely A is missing is equivalent to
covering I ∖ A and simultaneously avoiding A. -/
theorem lack_target111 (hA : A ⊆ I) (w : Fin d → Fin q) :
    lack111 I w = A ↔ needs111 (I \ A) w ∧ ∀ k, w k ∉ A := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
      by_contra! hn
      exact hi' (h ▸ (mem_filter.mpr ⟨hi,hn⟩ : i ∈ lack111 I w))
    · intro k hk
      rw [←h] at hk
      exact (mem_filter.mp hk).2 k rfl
  · rintro ⟨hc,hm⟩
    ext i
    constructor
    · intro h
      obtain ⟨hi,hz⟩ := mem_filter.mp h
      by_contra hn
      obtain ⟨k,hk⟩ := hc i (mem_sdiff.mpr ⟨hi,hn⟩)
      exact hz k hk
    intro hi
    exact mem_filter.mpr ⟨hA hi,fun k hk => hm k (hk.symm ▸ hi)⟩

theorem pattern_target111 (hA : A ⊆ I) (hB : B ⊆ J) (z : Fin d → Cell q) :
    pattern111 I J A B z ↔
      cover111 (I \ A) (J \ B) z ∧ ∀ k, (z k).1 ∉ A ∧ (z k).2 ∉ B := by
  rw [pattern111,lack_target111 hA,lack_target111 hB,cover111,forall_and]
  tauto

theorem pattern_both111 (hI : b.1 ∈ I) (hJ : b.2 ∈ J) (z : Fin d → Cell q) :
    pattern111 I J {b.1} {b.2} z ↔
      cover111 (I.erase b.1) (J.erase b.2) z ∧ ∀ k, compat b (z k) := by
  rw [pattern_target111 (singleton_subset_iff.mpr hI) (singleton_subset_iff.mpr hJ)]
  simp [compat,sdiff_singleton_eq_erase]

/-- The conditional identity for arbitrary requirement sets containing
the coordinates of b. It also covers empty remaining requirements. -/
theorem pattern_cond111 (d : ℕ) (hI : b.1 ∈ I) (hJ : b.2 ∈ J) (hz : 0 < bothMass111 t b) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) t =
      bothMass111 t b ^ d *
        chance (d:=d) (cover111 (I.erase b.1) (J.erase b.2)) (bothLaw111 t b) := by
  rw [← both_chance111 _ hz]
  exact congrArg (fun E => chance E t) (funext fun z => propext (pattern_both111 hI hJ z))

theorem pattern_cond_all111 (ht : Law t) (d : ℕ) (hI : b.1 ∈ I) (hJ : b.2 ∈ J) :
    chance (d:=d) (pattern111 I J {b.1} {b.2}) t =
      bothMass111 t b ^ d *
        chance (d:=d) (cover111 (I.erase b.1) (J.erase b.2)) (bothLaw111 t b) := by
  rcases (both_mass_bounds111 ht b).1.eq_or_lt with h|h
  · cases d with
    | zero =>
      have he (z : Fin 0 → Cell q) : pattern111 I J {b.1} {b.2} z ↔
          cover111 (I.erase b.1) (J.erase b.2) z := by
        rw [pattern_both111 hI hJ]
        simp
      simp [chance,wordWeight,he]
    | succ d =>
      rw [←h,zero_pow (by omega : d+1 ≠ 0),zero_mul]
      unfold chance
      refine sum_eq_zero fun z _ => ?_
      unfold wordWeight
      split
      · rename_i hz
        have hc := ((pattern_both111 hI hJ z).mp hz).2 0
        have he : t (z 0) ≤ bothMass111 t b := by
          rw [bothMass111,←both_mass111 ht]
          exact le_trans (le_of_eq (ite_eq_left hc).symm)
            (single_le_sum (f:=fun c => if compat b c then t c else 0)
              (fun c _ => ite_nonneg (ht.nn c) le_rfl) (mem_univ _))
        exact prod_eq_zero (mem_univ 0) (le_antisymm (he.trans_eq h.symm) (ht.nn _))
      exact rfl
  exact pattern_cond111 d hI hJ h

end PaperB.Overlap107
#print axioms PaperB.Overlap107.lack_target111
#print axioms PaperB.Overlap107.pattern_target111
#print axioms PaperB.Overlap107.pattern_both111
#print axioms PaperB.Overlap107.pattern_cond111
#print axioms PaperB.Overlap107.pattern_cond_all111
