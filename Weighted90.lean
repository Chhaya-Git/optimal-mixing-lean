module
public import Histogram89

@[expose] public section

/-! A uniform bijection gives a uniform word on the histogram slice.
The score may have either sign. -/

noncomputable section
open scoped Classical
open Finset
namespace PaperB.Penalty87

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

theorem weighted_fraction (h : Y → I) (F : (X → I) → ℝ) (a : X ≃ Y) :
    (∑ e : X ≃ Y, F (h ∘ e)) / (Fintype.card (X ≃ Y) : ℝ) =
      (∑ g ∈ HistBE50.slice X (HistBE50.freq h), F g) /
        (HistBE50.slice X (HistBE50.freq h)).card := by
  have hm : Set.MapsTo (fun e : X ≃ Y => h ∘ e) ↑(univ : Finset (X ≃ Y))
      ↑(HistBE50.slice X (HistBE50.freq h)) :=
    fun e _ => HistBE50.mem.mpr (HistBE50.perm e h)
  have hp : 0 < (ProjectBE50.maps h (h ∘ a)).card :=
    card_pos.mpr ⟨a, ProjectBE50.mem.mpr rfl⟩
  have hsum : (∑ e : X ≃ Y, F (h ∘ e)) =
      (∑ g ∈ HistBE50.slice X (HistBE50.freq h), F g) *
        (ProjectBE50.maps h (h ∘ a)).card := by
    rw [← sum_fiberwise_of_maps_to hm, sum_mul]
    apply sum_congr rfl
    intro g hg
    have hc := ProjectBE50.constant h g (h ∘ a)
      ((HistBE50.mem.mp hg).trans (HistBE50.perm a h).symm)
    calc
      _ = ∑ _ ∈ ProjectBE50.maps h g, F g := by
        exact sum_congr rfl fun e he => congrArg F (ProjectBE50.mem.mp he)
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc, mul_comm]
  rw [hsum, Fintype.card_equiv a, ProjectBE50.size h a, Nat.cast_mul,
    mul_div_mul_right _ _ (by positivity)]

end PaperB.Penalty87

#print axioms PaperB.Penalty87.weighted_fraction
