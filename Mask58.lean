module
public import Weight58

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

variable {e : Space i t → ℝ} {p r' : Space i t → V → ℝ} {W : V → V → ℝ}

def Mark (N : Network V) (x : V) (e : Space i t → ℝ) :=
  reads (star x) e ∧ Sees G N x e ∧ (∀ j, 0 ≤ e j) ∧ (∀ j, e j ≤ 1)

lemma reduced (g : regular G N) (hb : 0 < b) (hL : 0 ≤ L) (hh : 0 ≤ H)
    (hL' : L ≤ 1) (hl : ∀ y, Star53.act b t y ≤ L) (hs : Supported F)
    (hw : Allowed N b H x w) (he : Mark N x e) (hW : weightOK G W) :
    let μ := mass b i t
    mean μ (fun j => e j * multiplier N b x w j * F j x ^2) ≤
      1025 * mean μ (fun j => e j * F j x ^ 2) +
      8*L*H * mean μ (fun j => work F b W j x) := by
  intro μ
  obtain ⟨_,hw,hn,hu,hm⟩ := hw
  obtain ⟨_,he,he₀,he₁⟩ := he
  have k : Sees G N x (fun j => e j * w j) :=
    fun v hv j r h => congrArg₂ (· * ·) (he v hv j r h) (hw v hv j r h)
  have p := collected g hb hL hh hL' hl hs k (fun j => mul_nonneg (he₀ j) (hn j))
    (fun j => (mul_le_of_le_one_left (hn j) (he₁ j)).trans (hu j)) hW
  have v := mono (fun j => (pos hb j).le)
    (fun j => mul_le_mul_of_nonneg_left (squash hb N x F hn hm j) (he₀ j))
  unfold multiplier
  simp only [mul_add,add_mul,mul_one,mul_assoc,mul_left_comm (e _) (4:ℝ),
    mul_left_comm (e _) (1/2:ℝ),mul_left_comm (e _) (512:ℝ),Star53.add,scalar] at v ⊢
  dsimp only [μ]
  simp only [Y,mul_assoc] at v p
  linarith only [p,v]

end Raise58
