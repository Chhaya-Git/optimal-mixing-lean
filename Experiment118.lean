module
public import Reference117
public import Decorate117

@[expose] public section

/-! Joint law of a single independent decoration. Each admissible source and ordered word has mass 1/W. Both moments use this same description. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C : Type} [Fintype C] {d q : ℕ}

abbrev marked118 (C : Type) (d : ℕ) := C × (Fin d → C)

structure Experiment118 (E : C → (Fin d → C) → Prop)
    (μ : marked118 C d → ℝ) (W : ℝ) : Prop where
  law : Law μ
  pos : 0 < W
  flat : ∀ a z, E a z → μ (a,z) = 1/W
  legal : ∀ a z, 0 < μ (a,z) → E a z

def oneμ118 (d q : ℕ) (p : marked118 (Fin q) d) :=
  1/(q:ℝ) * oneWord114 d p.1 p.2

def twoμ118 (d q : ℕ) (p : marked118 (Cell q) d) :=
  1/(q:ℝ)^2 * productWord114 d p.1 p.2

theorem one_exp118 (hq : 3 ≤ q) (hd : q-1 ≤ d) :
    Experiment118 validOne114 (oneμ118 d q) (referenceSize117 d q) := by
  have h := one_flat_law114 hq
  refine ⟨(joint117 h (fun a _ => one_word_law114 hq hd a)).1,
    (reference_size117 hq hd).1,?_,?_⟩
  · intro a z hz
    rw [oneμ118,oneWord114,ite_eq_left hz,card_one114 hq,div_mul_div_comm,one_mul]
    rfl
  intro a z hz
  exact one_word_support114 a z (pos_of_mul_pos_right hz (by positivity : 0 ≤ 1/(q:ℝ)))

theorem two_exp118 (hq : 3 ≤ q) (hd : q-1 ≤ d) :
    Experiment118 valid (twoμ118 d q) ((referenceSize117 d q)^2) := by
  have h := cell_law (balanced_flat114 hq)
  refine ⟨(joint117 h (fun a _ => product_law114 hq hd a)).1,
    pow_pos (reference_size117 hq hd).1 2,?_,?_⟩
  · intro a z hz
    rw [twoμ118,productWord114,ite_eq_left hz,card_pair114 hq,div_mul_div_comm,
      one_mul,referenceSize117,mul_pow (q:ℝ)]
  intro a z hz
  exact product_support114 a z (pos_of_mul_pos_right hz (by positivity : 0 ≤ 1/(q:ℝ)^2))

end PaperB.Overlap107
#print axioms PaperB.Overlap107.one_exp118
#print axioms PaperB.Overlap107.two_exp118
