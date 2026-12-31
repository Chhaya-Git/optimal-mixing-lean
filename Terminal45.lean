module
public import Rec45

@[expose] public section

/-! Terminal sites at a fixed vertex: short and outside `T`, via `(eq:terminal)` with `j_* = 5`. -/
open scoped Classical
noncomputable section
open Real Finset PaperB Independent44 Marked44 Root44 Clipped44
open Rare44 (ind ind_pos ind_neg ind_nonneg)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Frame45 Rec45 Shape45 Cutoff45 Boundary44

namespace Terminal45
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {ℓ K : ℝ}

def price (ℓ : ℝ) : ℝ := exp (-ℓ / 10^6) + exp (-(exp ℓ / ℓ^10)) *
  (1 + exp ℓ / (2 * (Size45.D ℓ : ℝ)) + (exp ℓ / (2 * (Size45.D ℓ : ℝ)))^2 +
    (exp ℓ / (2 * (Size45.D ℓ : ℝ)))^3)

/-- The `R_5` term: under the first-experiment redraw of `S`, `EndPass` is constant on the
fibre, so the short-and-pass event has conditional probability at most `exp (-ℓ/10^6)`. -/
theorem end_hit (x : V) (s : LState G L) :
    (experiment L (S G x x x) (lim ℓ)).hit (fun t => Frame45.short L ℓ t x ∧
      EndPass L ℓ (S G x x x) t x) s ≤ exp (-ℓ / 10^6) := by
  set Y := S G x x x
  have hI : Indep G Y := S_indep G x x x
  have hg : x ∉ Y := fun h => G.loopless x (S_sub G x x x h)
  by_cases hs : EndPass L ℓ Y s x
  · refine le_trans (hit_mono _ (fun t ht => ht.1) s) ?_
    exact hs
  · have h0 : (experiment L Y (lim ℓ)).hit (fun t => Frame45.short L ℓ t x ∧
        EndPass L ℓ Y t x) s = 0 := by
      refine sum_eq_zero fun t _ => ?_
      rcases ((experiment L Y (lim ℓ)).nonneg s t).eq_or_lt with h | h
      · rw [← h, zero_mul]
      · have hl : lab L Y (lim ℓ) t = lab L Y (lim ℓ) s := by
          by_contra hc
          change 0 < ind (lab L Y (lim ℓ) t = lab L Y (lim ℓ) s) / _ at h
          rw [ind_neg hc, zero_div] at h
          exact lt_irrefl _ h
        have he := Stable45.end_stable L ℓ hI (subset_refl Y) hg (fun _ _ h => h) hl
        rw [ind_neg (fun h' => hs (he.mp h'.2)), mul_zero]
    rw [h0]
    exact (exp_pos _).le

variable (H : Frame G L ℓ K)
include H

theorem bound (x : V) :
    Rare44.mass (fun s : LState G L => Frame45.short L ℓ s x ∧
      ¬ Boundary44.inT G.nb (Frame45.short L ℓ s) (Size45.D ℓ) 4 x) ≤
      price ℓ * Fintype.card (LState G L) := by
  let St := setup H x
  let Lv := St.toLevels
  have hmono : Rare44.mass (fun s : LState G L => Frame45.short L ℓ s x ∧
      ¬ Boundary44.inT G.nb (Frame45.short L ℓ s) (Size45.D ℓ) 4 x) ≤
      Rare44.mass (fun s => St.short s (x,x) ∧ ¬ Lv.T s (4+1) (x,x)) :=
    Rare44.mass_mono fun s h => ⟨h.1, fun h5 => h.2 ⟨5, by norm_num, le_refl _, h5⟩⟩
  let X : Option (Fin 4 × (V × V)) → Rare44.Experiment (LState G L)
    | none => experiment L (S G x x x) (lim ℓ)
    | some (_, w) => experiment L (U G w.1 w.2 x) (lim ℓ)
  let p : Option (Fin 4 × (V × V)) → ℝ
    | none => exp (-ℓ / 10^6)
    | some _ => exp (-(exp ℓ / ℓ^10))
  have hp : ∀ a s, (X a).hit (fun t => Lv.termEv 4 t St.short (x,x) a) s ≤ p a := by
    rintro (_ | ⟨k, w⟩) s
    · exact end_hit x s
    · have hk : 5 - (k : ℕ) = (⟨3 - k.val, by omega⟩ : Fin 4).val + 2 := by
        show 5 - k.val = 3 - k.val + 2
        omega
      have h := tests H x ⟨3 - k.val, by omega⟩ w s
      rw [← hk] at h
      exact h
  have hd : (0:ℝ) ≤ exp ℓ := (exp_pos ℓ).le
  have hC : ∀ u, ((Lv.C u).card : ℝ) ≤ exp ℓ := St.card_C_le (exp ℓ) H.deg
  have h := Lv.terminal_rare 4 St.short (x,x) X p hp (exp ℓ) hd hC (exp (-ℓ / 10^6))
    (exp (-(exp ℓ / ℓ^10))) (exp_pos _).le le_rfl (fun _ _ => le_rfl)
  refine hmono.trans (h.trans (le_of_eq ?_))
  congr 1
  have hD : Lv.Dstar = 2 * (Size45.D ℓ : ℝ) := rfl
  simp only [price, sum_range_succ, sum_range_zero, hD]
  ring

end Terminal45
#print axioms Terminal45.end_hit
#print axioms Terminal45.bound
