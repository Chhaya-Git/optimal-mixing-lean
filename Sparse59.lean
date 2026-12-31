module
public import Drop59

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Trim59
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Local56 Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G N : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b z : ℝ} {s r : Space i t}
    {F : Space i t → V → ℝ}

open Rows55
variable {D : Finset V} {U : Finset V}

open Next57
variable {H : ℝ} {w : Space i t → ℝ}

variable {v : V} {W : V → V → ℝ} {R h : ℝ}

variable {D' : V → Finset V}

theorem sparse (hb : 0 < b) (hs : Supported F) (g : Directed G N D' h)
    (hw : weightOK G W) (hh : 0 < h) (hz : 0 < z) (hu : ∀ y, h * Star53.act b t y ≤ z^2)
    (hc : ∀ x, ∀ y ∈ D' x, ∑ v ∈ G.nb y ∩ ball G x, Star53.act b t v ≤ 1) :
    let a := Star53.act b t
    let μ := mass b i t
    mean μ ((data F b).J a N) - mean μ ((data F b).J a G) ≤
      4*z * (mean μ ((data F b).E a) + mean μ (fun j => ∑ x, a x * work F b W j x)) := by
  intro a μ
  have d := mono (fun j => (pos hb j).le) (drop hb hs g hh hz hu)
  have k := sum_le_sum (s:=univ) fun x _ => cover_row hb hs g hw x (hc x)
  rw [many,←mul_sum,many] at k
  have v := (div_le_iff₀' hh).mpr k
  have t (s : Space i t) :
      ∑ x, bill F b W x s = 3*(data F b).E a s + 2 * ∑ x, a x * work F b W s x := by
    change _ = 3 * energy a (F s) + _
    simp only [bill,energy,a,mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> exact sum_congr rfl fun x _ => by ring
  simp_rw [t] at v
  rw [Star53.add,scalar,scalar] at v
  have nn' : 0 ≤ mean μ (fun j => ∑ x, a x * work F b W j x) :=
    sum_nonneg fun s _ => mul_nonneg (pos hb s).le (sum_nonneg fun x _ =>
      mul_nonneg (rate_pos hb _ _).le (sum_nonneg fun v _ =>
        mul_nonneg (hw.1 _ _) (gnn hb _ _ _ _)))
  rw [Star53.sub,scalar,Star53.add] at d
  simp only [div_eq_mul_inv,mul_comm _ h⁻¹,scalar] at d v
  change mean μ ((data F b).J a N) - mean μ ((data F b).J a G) ≤
    z * (_ + mean μ ((data F b).E a)) at d
  dsimp only [a,μ] at *
  linarith only [d,mul_le_mul_of_nonneg_left v hz.le,mul_nonneg hz.le nn']
#print axioms sparse

end Trim59
