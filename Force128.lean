module
public import Uniform128
public import Slots128
public import Main127

@[expose] public section

/-! Probability that a uniformly permuted reference pairing contains any prescribed disjoint pairs. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {I : Type} [Fintype I] {k m : ℕ}

def chance128 (k m : ℕ) : ℝ :=
  (m.descFactorial k : ℝ) * 2^k / ((2*m).descFactorial (2*k) : ℝ)

theorem force128 (e : Fin m × Bool ≃ I) (t : Fin k × Bool ↪ I) :
    ((univ.filter fun σ : Equiv.Perm I =>
       ∀ i, mate115 e σ (t (i,true)) = t (i,false)).card : ℝ) /
        Fintype.card (Equiv.Perm I) = chance128 k m := by
  let S := fun f : Fin k × Bool ↪ Fin m × Bool =>
    ∀ i, ((f (i,true)).1, !(f (i,true)).2) = f (i,false)
  let T := fun f : Fin k × Bool ↪ I => S (f.trans e.symm.toEmbedding)
  have ha : (univ.filter T).card = (univ.filter S).card := by
    refine card_equiv (Equiv.embeddingCongr (Equiv.refl _) e.symm) ?_
    intro x
    simp only [mem_filter,mem_univ,true_and]
    rfl
  have hb : (univ.filter fun σ : Equiv.Perm I =>
       ∀ i, mate115 e σ (t (i,true)) = t (i,false)).card =
      (univ.filter fun σ : Equiv.Perm I => T (t.trans σ.toEmbedding)).card := by
    refine card_equiv (Equiv.symmEquiv I I) ?_
    intro σ
    simp only [mem_filter,mem_univ,true_and,T,S]
    refine forall_congr' fun i => ?_
    exact σ.eq_symm_apply.symm.trans e.eq_symm_apply.symm
  have hc : Fintype.card I = 2*m := by
    rw [←Fintype.card_congr e, Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
  have hd : (univ.filter S).card = m.descFactorial k * 2^k := slots128 k m
  rw [hb]
  have hu := uniform128 t T
  rw [Fintype.card_embedding_eq,hc,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,mul_comm k 2] at hu
  refine Eq.trans ?_ (hu.trans ?_)
  · congr 3
    ext σ
    simp
  have hi := congrArg (Nat.cast : ℕ → ℝ) (ha.trans hd)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hi
  rw [chance128,←hi]
  congr 3
  ext f
  simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.force128
