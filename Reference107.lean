module
public import Cells107
public import WordSplit107

@[expose] public section

/-! A letter records the two colours at the opposite end of a stub.
A word is valid exactly when it is proper in both coordinates and
sees every permitted colour in each coordinate. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

abbrev Cell (q : ℕ) := Fin q × Fin q

def cell (x : Fin q → Fin q → ℝ) (a : Cell q) := x a.1 a.2

def compat (a b : Cell q) := b.1 ≠ a.1 ∧ b.2 ≠ a.2

def valid (a : Cell q) (z : Fin d → Cell q) :=
  (∀ i, compat a (z i)) ∧
  (∀ k ≠ a.1, ∃ i, (z i).1 = k) ∧ (∀ k ≠ a.2, ∃ i, (z i).2 = k)

def ref (x : Fin q → Fin q → ℝ) (a b : Cell q) :=
  if compat a b then cell x b / avail x a.1 a.2 else 0

theorem cell_law (H : Balanced x) : Law (cell x) := by
  refine ⟨fun a => H.nn _ _,?_⟩
  rw [Fintype.sum_prod_type]
  exact total H

theorem compat_sum (a : Cell q) :
    (∑ b, if compat a b then cell x b else 0) = avail x a.1 a.2 := by
  rw [Fintype.sum_prod_type]
  have erase (j : Fin q) : univ.erase j = univ.filter (fun i => i ≠ j) := by
    ext i
    simp
  simp only [avail,erase,sum_filter,compat,cell]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i = a.1 <;> simp [h]

theorem ref_law (H : Balanced x) (a : Cell q) : Law (ref x a) := by
  have hm := positive H a.1 a.2
  constructor
  · intro b
    unfold ref
    split
    · exact div_nonneg ((cell_law H).nn _) hm.le
    · exact le_rfl
  have he (b : Cell q) : ref x a b =
      (if compat a b then cell x b else 0)/avail x a.1 a.2 := by
    unfold ref
    split <;> simp
  simp_rw [he]
  rw [←sum_div,compat_sum,div_self hm.ne']

/-- Only positive source types need a word law. -/
structure Profile (x : Fin q → Fin q → ℝ) (P : Cell q → (Fin d → Cell q) → ℝ) : Prop where
  bal : Balanced x
  len : 0 < d
  law : ∀ a, 0 < cell x a → Law (P a)
  support : ∀ a, 0 < cell x a → ∀ z, 0 < P a z → valid a z
  reversal : ∀ a b, cell x a * freq (P a) b = cell x b * freq (P b) a

variable (D : Profile x P) {a b : Cell q}
include D

theorem Profile.neighbour (ha : 0 < cell x a) (hb : 0 < freq (P a) b) :
    compat a b ∧ 0 < cell x b := by
  obtain ⟨z,hz,i,rfl⟩ := freq_witness hb
  refine ⟨(D.support a ha z hz).1 i,?_⟩
  rcases ((cell_law D.bal).nn (z i)).eq_or_lt with h|h
  · have he := D.reversal a (z i)
    rw [← h,zero_mul] at he
    exact ((mul_pos ha hb).ne he.symm).elim
  exact h

theorem Profile.positive_ref (ha : 0 < cell x a) : ∀ b, 0 < freq (P a) b → 0 < ref x a b := by
  intro b hb
  obtain ⟨hc,hx⟩ := D.neighbour ha hb
  rw [ref,ite_eq_left hc]
  exact div_pos hx (positive D.bal _ _)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cell_law
#print axioms PaperB.Overlap107.ref_law
#print axioms PaperB.Overlap107.Profile.positive_ref
