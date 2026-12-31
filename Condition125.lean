module
public import Choose125
public import Partition125

@[expose] public section

/-! A lower-tail form of small-subgraph conditioning. Ordinary and planted cell frequencies and a second moment suffice. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {ι : Type} {l : Filter ι} {W : ι → Type} [∀ n, Fintype (W n)]
    {P X : ∀ n, W n → ℝ} {G : ∀ n, W n → Prop}
    {Y : ∀ n, W n → ℕ → ℕ} {a t : ℕ → ℝ}


def prefix125 (Y : ∀ n, W n → ℕ → ℕ) (k : ℕ) (n : ι) (w : W n) (i : Fin k) :=
  Y n w i.val

def ordinary125 (l : Filter ι) (P : ∀ n, W n → ℝ) (Y : ∀ n, W n → ℕ → ℕ)
    (a : ℕ → ℝ) :=
  ∀ (k : ℕ) (x : Fin k → ℕ), Tendsto (fun n =>
    atom125 (P n) (prefix125 Y k n) x) l (nhds (law125 a x))

def weighted125 (l : Filter ι) (P X : ∀ n, W n → ℝ) (Y : ∀ n, W n → ℕ → ℕ)
    (a t : ℕ → ℝ) :=
  ∀ (k : ℕ) (x : Fin k → ℕ), Tendsto (fun n =>
    atom125 (shift125 (P n) (X n)) (prefix125 Y k n) x) l
      (nhds (law125 a x * tilt125 a t x))

theorem condition125 (hp : ∀ᶠ n in l, Law (P n)) (ht : ∀ i, t i = -1 ∨ 0 < 1+t i)
    (hs : Summable (fun i => a i * (t i)^2))
    (hr : Summable (fun i => invCost125 (a i) (t i)))
    (hg : ∀ᶠ n in l, ∀ w, G n w → ∀ i, Y n w i = 0 ∨ 0 < 1+t i)
    (hB : Tendsto (fun n => sq125 (P n) (X n)) l (nhds (full125 a t)))
    (hP : ordinary125 l P Y a) (hQ : weighted125 l P X Y a t)
    {b ε : ℝ} (hb : 0 < b) (he : 2*b*inverse125 a t < ε) :
    ∀ᶠ n in l, bad125 (P n) (X n) (G n) b < ε := by
  obtain ⟨k,hk⟩ := choose_lengths125 hs hr he
  obtain ⟨m,hm⟩ := choose_box125 a t ht k hk
  have hn (x : Fin k → ℕ) : 0 ≤ tilt125 a t x := by
    refine prod_nonneg fun i _ => ?_
    unfold ratio125
    have h : 0 ≤ 1+t i.val := by rcases ht i.val with h|h <;> linarith only [h]
    exact mul_nonneg (exp_pos _).le (pow_nonneg h _)
  refine lower_cells125 P X G (prefix125 Y k) hp (box125 k m) (law125 a)
    (tilt125 a t) ?_ hn hb hB (hP k) (hQ k) hm
  filter_upwards [hg] with n h
  exact fun w hw => tilt_pos125 a t _ (fun i => h w hw i.val)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.condition125
