module
public import Incidence89

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real
variable {V T : Type*} [Fintype V]

/-- The source class of z. The type includes the membership bit of Y. -/
def sourceClass (τ : V → T) (z : V) := univ.filter (fun x => τ x = τ z)

theorem source_pos (τ : V → T) (z : V) : 0 < (sourceClass τ z).card :=
  card_pos.mpr ⟨z, by simp [sourceClass]⟩

/-- Average a function over the targets of all directed stubs in the
source class of z. Every vertex in that class uses the same row law. -/
def rowMean (G : Network V) (d : ℕ) (τ : V → T) (z : V) (g : V → ℝ) :=
  ((∑ x ∈ sourceClass τ z, ∑ y ∈ G.nb x, g y) / (sourceClass τ z).card) / d

def unionsOf (τ : V → T) (Y : Finset V) : Prop :=
  ∀ z ∈ Y, ∀ x, τ x = τ z → x ∈ Y

theorem sum_means (τ : V → T) (Y : Finset V) (hY : unionsOf τ Y) (f : V → ℝ) :
    (∑ z ∈ Y, (∑ x ∈ sourceClass τ z, f x) / (sourceClass τ z).card) =
      ∑ x ∈ Y, f x := by
  have hy (z : V) (hz : z ∈ Y) : sourceClass τ z = Y.filter (fun x => τ x = τ z) := by
    ext x
    simp only [sourceClass, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨hY z hz x h,h⟩, fun h => h.2⟩
  calc
    _ = ∑ z ∈ Y, ∑ x ∈ Y, if τ z = τ x then f x / (sourceClass τ x).card else 0 := by
      apply sum_congr rfl
      intro z hz
      rw [sum_div, ← sum_filter, show Y.filter (fun x => τ z = τ x) = sourceClass τ z by
        rw [hy z hz]; ext; simp [eq_comm]]
      apply sum_congr rfl
      intro x hx
      have ht := (mem_filter.mp hx).2
      rw [show sourceClass τ x = sourceClass τ z by unfold sourceClass; rw [ht]]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter, ← hy x hx, sum_const, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr (source_pos τ x)))

theorem sum_target (G : Network V) (d : ℕ) (τ : V → T) (Y : Finset V)
    (hY : unionsOf τ Y) (B : Finset V) :
    (∑ z ∈ Y, rowMean G d τ z (fun y => if y ∈ B then 1 else 0)) =
      arcs G Y B / d := by
  unfold rowMean
  rw [← sum_div, sum_means τ Y hY]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [← sum_filter, show (G.nb x).filter (· ∈ B) = G.nb x ∩ B by ext; simp]
  simp

theorem mean_congr (G : Network V) (d : ℕ) (τ : V → T) (z : V)
    (f g : V → ℝ) (he : ∀ x, τ x = τ z → ∀ y ∈ G.nb x, f y = g y) :
    rowMean G d τ z f = rowMean G d τ z g := by
  unfold rowMean
  congr 2
  exact sum_congr rfl fun x hx => sum_congr rfl (he x (mem_filter.mp hx).2)

theorem mean_one (G : Network V) (d : ℕ) (hd : 0 < d)
    (reg : ∀ z, (G.nb z).card = d) (τ : V → T) (z : V) :
    rowMean G d τ z (fun _ => 1) = 1 := by
  have hc : (0:ℝ) < (sourceClass τ z).card := Nat.cast_pos.mpr (source_pos τ z)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  simp only [rowMean,sum_const,nsmul_eq_mul,mul_one,reg]
  field_simp

theorem mean_sum {I : Type*} (G : Network V) (d : ℕ) (τ : V → T) (z : V)
    (S : Finset I) (f : I → V → ℝ) :
    (∑ i ∈ S, rowMean G d τ z (f i)) = rowMean G d τ z (fun y => ∑ i ∈ S, f i y) := by
  unfold rowMean
  rw [← sum_div, ← sum_div, sum_comm]
  congr 2
  exact sum_congr rfl (fun _ _ => sum_comm)

end PaperB.Penalty87
#print axioms PaperB.Penalty87.sum_means
#print axioms PaperB.Penalty87.sum_target
