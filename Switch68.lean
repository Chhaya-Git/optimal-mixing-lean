module
public import Predict68

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Local56
variable {A : Type*} {D : Ω → A} {s : Ω} {f p φ : Ω → ℝ} {δ : ℝ}

lemma point {a b c : ℝ} (hx : 0 ≤ c) (hu : c ≤ L) :
    c*a^2 ≤ (2*b^2)*c+(2*L)*(a-b)^2 := by
  have e : a^2 ≤ 2*b^2+2*(a-b)^2 := by nlinarith [sq_nonneg (a-2*b)]
  linarith only [mul_le_mul_of_nonneg_left e hx,mul_le_mul_of_nonneg_right hu (sq_nonneg (a-b))]

theorem estimate (h : ∀ j, 0 ≤ μ j) (hs : ∑ j, μ j = 1) (hl : 0 ≤ L)
    (hp : ∀ j, 0 ≤ p j) (hu : ∀ j, p j ≤ L) (f : Ω → ℝ)
    (hφ : |φ s| ≤ 1) (ho : ∀ j, μ j ≠ 0 → |φ j-φ s| ≤ δ) :
    mean μ (fun j => p j*(test φ f j)^2) ≤
      2*mean μ p*mean μ (fun j => (test φ f j)^2) +
      4*L*fluct μ f + 4*L*δ^2*mean μ (fun j => f j^2) := by
  have u := mono h (fun j => point (a:=test φ f j) (b:=mean μ (test φ f)) (hp j) (hu j))
  rw [Star53.add,scalar,scalar] at u
  have hn : 0 ≤ mean μ p := sum_nonneg fun j _ => mul_nonneg (h j) (hp j)
  have v := mul_le_mul_of_nonneg_left (jensen h hs (test φ f)) hn
  have w := mul_le_mul_of_nonneg_left (smooth h hs f hφ ho) hl
  change _ ≤ _ + 2*L*fluct μ (test φ f) at u
  linarith only [u,v,w]

theorem average_switch (h : ∀ j, 0 < μ j) (hl : 0 ≤ L)
    (hp : ∀ j, 0 ≤ p j) (hu : ∀ j, p j ≤ L) (f : Ω → ℝ)
    (hφ : ∀ i, |φ i| ≤ 1) (ho : ∀ i j, D j = D i → |φ j-φ i| ≤ δ) :
    mean μ (fun j => p j*(test φ f j)^2) ≤
      2*mean μ (fun j => avg μ D p j * (test φ f j)^2) +
      4*L*mean μ (fun j => fluct (K μ D j) f) + 4*L*δ^2*mean μ (fun j => f j^2) := by
  have a := mono (fun j => (h j).le) (fun i =>
    estimate (nn h D i) (stoch h D i) hl hp hu f (hφ i) (fun j hj => ho i j (matchK hj)))
  simp_rw [mul_assoc 2 (mean _ p) _] at a
  change mean μ (avg μ D _) ≤ mean μ (fun i => 2*(avg μ D p i * avg μ D
    (fun j => (test φ f j)^2) i)+4*L*fluct (K μ D i) f+4*L*δ^2*avg μ D _ i) at a
  rw [preserve h,Star53.add,Star53.add,scalar,project h (known μ D p),scalar,scalar,preserve h] at a
  exact a
#print axioms average_switch

end Smooth68
