module
public import Graph62

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Rows63
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Weight60 Trim59 Free45
variable {G N : Network V} {D : V → Finset V} {h z H d : ℝ}
    {X : Finset V} {p f K : V → ℝ}

open Pale61 Cut62
variable {a w u r ℓ m C₀ P : ℝ}
variable {R t : ℝ}

/-- A linear relative cut with additive cost proportional to the two masses.
It suffices here to test the first side on indicator vectors. -/
def Cuts (G : Network V) (r R : ℝ) :=
  ∀ (S : Finset V) (y : V → ℝ), (∀ x, 0 ≤ y x) → (∀ x, y x ≤ 1) →
    |(∑ x ∈ S, ∑ z ∈ G.nb x, y z) - S.card * (r * ∑ z, y z)| ≤
      S.card * (r * ∑ z, y z)/4 + R * (S.card + ∑ z, y z)

lemma change_scale (hr : Cuts G r R) (hL : 0 < L) (hp : ∀ x, p x ^2 ≤ L) (S : Finset V) :
    |∑ x ∈ S, (total G p x - r * (∑ z, p z ^2))| ≤
      S.card * (r * ∑ z, p z ^2)/4 + R*(S.card * L + ∑ z, p z ^2) := by
  have a := hr S (masses p L) (fun x => div_nonneg (sq_nonneg _) hL.le)
    (fun x => (div_le_one hL).mpr (hp x))
  simp only [masses,←sum_div,←mul_div_assoc,←sub_div,abs_div,abs_of_pos hL] at a
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold total
  refine le_trans ((div_le_iff₀ hL).mp a) ?_
  exact le_of_eq (by field_simp)

theorem rows (c : Cuts G r R) (hr : 0 ≤ r) (hL : 0 < L)
    (hR : 4*R ≤ r*P) (hw : R*L ≤ w) (hp : ∀ x, p x ^2 ≤ L) :
    Averages (total G p) (r * ∑ z, p z ^ 2) w P := by
  intro S k
  refine (change_scale c hL hp S).trans ?_
  have u := sum_nonneg (s:=univ) fun x _ => sq_nonneg (p x)
  have b : 4*R ≤ r*S.card := hR.trans (mul_le_mul_of_nonneg_left k hr)
  linarith only [mul_le_mul_of_nonneg_right b u,
    mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) S.card)]

end Rows63
