module
public import Load59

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

theorem corner (hb : 0 < b) (hs : Supported F) (hy : y ∈ G.nb x)
    (hw : weightOK G W) (h : ∑ v ∈ G.nb y ∩ ball G x, Star53.act b t v ≤ 1) :
    let μ := mass b i t
    mean μ (fun s => sumA b y s * F s x ^2) ≤
      3 * mean μ (fun s => F s x ^2) + 2 * mean μ (fun s => work F b W s x) := by
  intro μ
  have q := outside hb hs x y hy hw
  have p := mono (fun j => (pos hb j).le) fun s => inside hb x y s h F
  have a (s : Space i t) :
      sumA b y s * F s x ^ 2 = (∑ v ∈ G.nb y \ ball G x, piece b F x y v s) +
      ∑ v ∈ G.nb y ∩ ball G x, piece b F x y v s := by
    rw [←pieces, ← sum_sdiff (inter_subset_left (s₁:=G.nb y) (s₂:=ball G x))]
    have e : G.nb y \ (G.nb y ∩ ball G x) = G.nb y \ ball G x := by
      ext v; simp
    rw [e]
  simp_rw [a]
  rw [Star53.add]
  dsimp only [μ]
  linarith only [q,p]

lemma young {a l K : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (hz : 0 < z) (hh : 0 < h)
    (hu : h*l ≤ z^2) (hk : 0 < K) (e g : ℝ) :
    a*l*(-e*g) ≤ z/2 * (a*K*e^2/h + a*l*g^2/K) := by
  have u : l*(-e*g) ≤ z/2*(K*e^2/h + l*g^2/K) := by
    field_simp
    apply le_of_mul_le_mul_left _ hz
    nlinarith only [sq_nonneg (h*l*g + z*K*e),
      mul_le_mul_of_nonneg_left (sub_nonneg.mpr hu) (mul_nonneg (mul_nonneg hh.le hl.le)
        (sq_nonneg g))]
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [mul_le_mul_of_nonneg_left u ha]

end Trim59
