module
public import Joint126

@[expose] public section

/-! Mixed factorial moments determine every fixed cell, in both the ordinary and the weighted experiments. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {ι : Type} {l : Filter ι} {Ω : ι → Type} [∀ n, Fintype (Ω n)]
  {p X : ∀ n, Ω n → ℝ} {Y : ∀ n, Ω n → ℕ → ℕ} {a t : ℕ → ℝ}

def mixed126 (l : Filter ι) (p : ∀ n, Ω n → ℝ) (Y : ∀ n, Ω n → ℕ → ℕ)
    (a : ℕ → ℝ) :=
  ∀ k, joint126 l p (prefix125 Y k) (fun i => a i.val)

theorem ordinary_of126 (hp : ∀ᶠ n in l, ∀ w, 0 ≤ p n w)
    (hm : mixed126 l p Y a) : ordinary125 l p Y a := by
  intro k x
  exact joint_atom126 hp (hm k) x

def shifted126 (p X : ∀ n, Ω n → ℝ) := fun n => shift125 (p n) (X n)

def meanShift126 (a t : ℕ → ℝ) := fun i => a i * (1+t i)

theorem weighted_of126 (hp : ∀ᶠ n in l, ∀ w, 0 ≤ p n w)
    (hx : ∀ᶠ n in l, ∀ w, 0 ≤ X n w)
    (hm : mixed126 l (shifted126 p X) Y (meanShift126 a t)) :
    weighted125 l p X Y a t := by
  intro k x
  rw [←planted126]
  have hn : ∀ᶠ n in l, ∀ w, 0 ≤ shifted126 p X n w := by
    filter_upwards [hp,hx] with n hn hu
    exact fun w => mul_nonneg (hn w) (hu w)
  exact ordinary_of126 hn hm k x

end PaperB.Overlap107
#print axioms PaperB.Overlap107.ordinary_of126
#print axioms PaperB.Overlap107.weighted_of126
