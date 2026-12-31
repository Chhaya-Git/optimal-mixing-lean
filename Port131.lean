module
public import Reference131

@[expose] public section

/-! On the open ball of radius η/d for the directed edge frequencies,
every occupied label has multiplicity per vertex within η of d/M. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1400000

theorem port131 {d q : ℕ} (hq : 3 ≤ q) (hd : q-1 ≤ d) (η : ℝ) (hη : 0 < η) :
    ∃ U : Set (OneData114 d q), IsOpen U ∧ (oneFlat114 q,oneWord114 d) ∈ U ∧
      ∀ {n : ℕ} [Nonempty (Fin n)] (f : Fin n → marked118 (Fin q) d),
        (∀ v, validOne114 (f v).1 (f v).2) → singleData115 f ∈ U →
        ∀ z, |((univ.filter fun w => ports115 f w = ports115 f z).card:ℝ) / n -
          (d:ℝ)/mOne117 q| < η := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨ho,hm⟩ := one_ball117 hq hd (show 0 < η/(d:ℝ) by positivity)
  refine ⟨_,ho,hm,?_⟩
  intro n _ f hf hu z
  let a := (f z.1).1
  let b := (f z.1).2 z.2
  have hz := hu a b ((one_mem117 a b).mpr ((hf z.1).1 z.2))
  change |centre115 f a * freq (words115 f a) b - 1/mOne117 q| < η/d at hz
  rw [←ports_eq115,emp115,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_mul,lt_div_iff₀ hd'] at hz
  have hc : (univ.filter fun w => ports115 f w = ports115 f z).card =
      hist115 (ports115 f) (a,b) := by
    unfold hist115
    apply congrArg Finset.card
    ext w
    simp only [mem_filter]
    rfl
  rw [hc]
  refine lt_of_eq_of_lt ?_ hz
  have hmul (x : ℝ) : |x * (d:ℝ)| = |x| * d := by rw [abs_mul,abs_of_pos hd']
  rw [←hmul,sub_mul]
  congr 1
  field_simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.port131
