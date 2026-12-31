module
public import Main126
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! A permutation of the codomain sends any fixed embedding to a
uniform embedding. Double averaging avoids counting the extensions. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000
variable {A I : Type} [Fintype A] [Fintype I]

theorem uniform_sum128 (x : A ↪ I) (F : (A ↪ I) → ℝ) :
    (∑ σ : Equiv.Perm I, F (x.trans σ.toEmbedding)) / Fintype.card (Equiv.Perm I) =
      (∑ y, F y) / Fintype.card (A ↪ I) := by
  have : Nonempty (A ↪ I) := ⟨x⟩
  have hs (y : A ↪ I) :
      (∑ σ : Equiv.Perm I, F (y.trans σ.toEmbedding)) =
      ∑ σ : Equiv.Perm I, F (x.trans σ.toEmbedding) := by
    obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair x y x.injective y.injective
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => congrArg F ?_
    exact Function.Embedding.ext fun a => congrArg σ (hτ a).symm
  have ht (σ : Equiv.Perm I) :
      (∑ y : A ↪ I, F (y.trans σ.toEmbedding)) = ∑ y, F y := by
    refine Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl A) σ) _ _ fun y => ?_
    exact congrArg F (Function.Embedding.ext fun _ => rfl)
  have he := sum_congr (s₁:=univ) rfl fun y _ => hs y
  rw [sum_comm] at he
  simp only [ht,sum_const,card_univ,nsmul_eq_mul] at he
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith only [he]

theorem uniform128 (x : A ↪ I) (P : (A ↪ I) → Prop) :
    ((univ.filter fun σ : Equiv.Perm I => P (x.trans σ.toEmbedding)).card:ℝ) /
        Fintype.card (Equiv.Perm I) =
      ((univ.filter P).card:ℝ) / Fintype.card (A ↪ I) := by
  rw [←sum_boole,←sum_boole]
  exact uniform_sum128 x (fun y => if P y then 1 else 0)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.uniform_sum128
#print axioms PaperB.Overlap107.uniform128
