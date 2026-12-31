module
public import HistBE50

@[expose] public section

/-! A uniform bijection to labelled points gives uniform label strings with the prescribed histogram. -/
noncomputable section
open scoped Classical
open Finset Real
namespace ProjectBE50
set_option maxHeartbeats 1700000
variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {g : X → I} {f : I → ℕ} {n d m s t : ℕ}

open HistBE50

def maps (h : Y → I) (g : X → I) :=
  (univ : Finset (X ≃ Y)).filter (fun e : X ≃ Y => h ∘ e = g)

def hits (X : Type*) [Fintype X] (h : Y → I) (P : (X → I) → Prop) :=
  (univ : Finset (X ≃ Y)).filter (fun e : X ≃ Y => P (h ∘ e))

omit [Fintype I] in
lemma mem {h : Y → I} {e : X ≃ Y} : e ∈ maps h g ↔ h ∘ e = g := by simp [maps]

omit [Fintype I] in
lemma constant (h : Y → I) (g₁ g₂ : X → I) (he : freq g₁ = freq g₂) :
    (maps h g₁).card = (maps h g₂).card := by
  obtain ⟨e,he⟩ := orbit g₁ g₂ he
  symm
  refine card_nbij' (fun i => e.trans i) (fun i => e.symm.trans i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [SetLike.mem_coe,mem]
    exact (congrArg (fun f : X → I => f ∘ e) (mem.mp hi)).trans he
  · intro i hi
    rw [SetLike.mem_coe,mem]
    have t := (mem.mp hi).trans he.symm
    funext x
    simpa using congrFun t (e.symm x)
  · intro i _
    ext
    simp
  intro i _
  ext
  simp

theorem count (h : Y → I) (P : (X → I) → Prop) (a : X ≃ Y) :
    (hits X h P).card =
      ((slice X (freq h)).filter P).card * (maps h (h ∘ a)).card := by
  have he : Set.MapsTo (fun e : X ≃ Y => h ∘ e) ↑(hits X h P)
      ↑((slice X (freq h)).filter P) := by
    intro e he
    exact mem_filter.mpr ⟨HistBE50.mem.mpr (perm _ _),(mem_filter.mp he).2⟩
  rw [card_eq_sum_card_fiberwise he,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun g hg => ?_
  obtain ⟨hf,hp⟩ := mem_filter.mp hg
  have h₁ : (hits X h P).filter (fun e : X ≃ Y => h ∘ e = g) = maps h g := by
    ext e
    simp only [mem_filter,hits,mem_univ,true_and,mem]
    exact and_iff_right_of_imp (fun t => t.symm ▸ hp)
  rw [h₁]
  exact constant h _ _ ((HistBE50.mem.mp hf).trans (perm _ _).symm)

theorem size (h : Y → I) (a : X ≃ Y) :
    (Fintype.card X).factorial =
      (slice X (freq h)).card * (maps h (h ∘ a)).card := by
  simpa [hits,Fintype.card_equiv a] using count h (fun _ => True) a

theorem fraction (h : Y → I) (P : (X → I) → Prop) (a : X ≃ Y) :
    ((hits X h P).card:ℝ)/(Fintype.card X).factorial =
      (((slice X (freq h)).filter P).card:ℝ)/(slice X (freq h)).card := by
  have hp : 0 < (maps h (h ∘ a)).card := card_pos.mpr ⟨a,mem.mpr rfl⟩
  rw [count h P a,size h a,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by positivity)]

end ProjectBE50
#print axioms ProjectBE50.fraction
