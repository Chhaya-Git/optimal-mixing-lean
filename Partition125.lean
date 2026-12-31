module
public import Projection125
public import Error125
public import Loss125

@[expose] public section

/-! Control the lower tail by the unweighted and tilted frequencies of a finite set of cells. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {Ω I : Type} [Fintype Ω] {p X : Ω → ℝ} {Y : Ω → I} {S : Finset I} {r : I → ℝ}


theorem partition125 (hp : Law p) (X : Ω → ℝ) (G : Ω → Prop) (Y : Ω → I)
    (S : Finset I) (r : I → ℝ)
    (hr : ∀ w, G w → 0 < r (Y w)) (hn : ∀ i, 0 ≤ r i) {a : ℝ} (ha : 0 < a) :
    bad125 p X G a ≤ loss125 a (sq125 p X) (atom125 p Y)
      (atom125 (shift125 p X) Y) r S := by
  have hb := error125 hp X G Y S r hr hn ha
  rw [atom_sum125 p Y S (fun _ => 1),atom_sum125 p Y S (fun i => 1/r i),
    project125 p X Y S r] at hb
  simpa only [loss125,mul_one,one_mul,div_eq_mul_inv] using hb

open Filter

theorem lower_cells125 {ι : Type} {l : Filter ι} {W : ι → Type} [∀ n, Fintype (W n)]
    (P X : ∀ n, W n → ℝ) (G : ∀ n, W n → Prop) (Y : ∀ n, W n → I)
    (hp : ∀ᶠ n in l, Law (P n)) (S : Finset I) (f r : I → ℝ)
    (hr : ∀ᶠ n in l, ∀ w, G n w → 0 < r (Y n w)) (hn : ∀ i, 0 ≤ r i)
    {a B ε : ℝ} (ha : 0 < a)
    (hB : Tendsto (fun n => sq125 (P n) (X n)) l (nhds B))
    (hP : ∀ i, Tendsto (fun n => atom125 (P n) (Y n) i) l (nhds (f i)))
    (hQ : ∀ i, Tendsto (fun n => atom125 (shift125 (P n) (X n)) (Y n) i) l (nhds (f i*r i)))
    (he : err125 a B (∑ i ∈ S, f i) (∑ i ∈ S, f i/r i) (∑ i ∈ S, f i*(r i)^2) < ε) :
    ∀ᶠ n in l, bad125 (P n) (X n) (G n) a < ε := by
  have hl := loss_limit125 (P:=fun n => atom125 (P n) (Y n))
    (Q:=fun n => atom125 (shift125 (P n) (X n)) (Y n)) a S hB hP hQ
  filter_upwards [hp,hr,hl.eventually (gt_mem_nhds he)] with n hn' hr' ht
  exact (partition125 hn' (X n) (G n) (Y n) S r hr' hn ha).trans_lt ht

end PaperB.Overlap107
#print axioms PaperB.Overlap107.partition125
#print axioms PaperB.Overlap107.lower_cells125
