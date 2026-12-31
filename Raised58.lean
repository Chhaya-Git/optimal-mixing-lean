module
public import Global58

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Raise58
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

lemma raised (g : regular G N) (hb : 0 < b) (hL : 0 ≤ L) (hh : 0 ≤ H)
    (hu' : L ≤ 1) (hl : ∀ y, Star53.act b t y ≤ L)
    (hs : Supported F) (hw : Sees G N x w) (hn : ∀ j, 0 ≤ w j) (hu : ∀ j, w j ≤ H)
    (hm : ∀ j, w j ≤ 1 + M N b x j)
    {W : V → V → ℝ} (hW : weightOK G W) :
    let μ := mass b i t
    mean μ (fun j => (1+w j * (M N b x j * damp (B N b x j))) * F j x ^ 2) ≤
      1025 * mean μ (fun j => F j x ^ 2) +
      8*L*H * mean μ (fun j => work F b W j x) := by
  intro μ
  have p := collected g hb hL hh hu' hl hs hw hn hu hW
  have v := mono (fun j => (pos hb j).le) (squash hb N x F hn hm)
  rw [scalar,Star53.add,scalar,scalar] at v
  unfold Y at p v
  simp only [add_mul,one_mul,Star53.add,mul_assoc] at p v ⊢
  dsimp only [μ]
  linarith only [p,v]

end Raise58
