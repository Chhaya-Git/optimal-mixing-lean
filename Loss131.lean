module
public import Collision131
public import Relax131

@[expose] public section

/-! The cost of collisions is bounded uniformly over all decorations. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {K V : Type} [Fintype K] [Fintype V] {q d n : ℕ}

theorem loss131 (ρ : Equiv.Perm K) (f : V → marked118 (Fin q) d) :
    let n := Fintype.card V
    let k := Fintype.card K
    compatible130 ρ f ≤ relaxed131 ρ f ∧
    relaxed131 ρ f ≤ compatible130 ρ f + (n^k - n.descFactorial k) * (d*(d-1))^k := by
  rw [free_eq131]
  let A := univ.filter (joined131 ρ f)
  let S := (univ : Finset (K → letter131 V d))
  have hd : d.descFactorial 2 = d*(d-1) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_one,mul_comm]
  have hs : S.card = (Fintype.card V)^(Fintype.card K)*(d*(d-1))^(Fintype.card K) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_embedding_eq,
      Fintype.card_fin,Fintype.card_bool,hd,mul_pow]
  have hf : (S.filter free131).card =
      (Fintype.card V).descFactorial (Fintype.card K)*(d*(d-1))^(Fintype.card K) := by
    rw [← Fintype.card_subtype,←Fintype.card_congr (letters131 K V d),
      Fintype.card_subtype,count_good128]
  refine ⟨card_filter_le _ _,?_⟩
  have hu := card_filter_add_card_filter_not (s := S) free131
  rw [hs,hf] at hu
  have hv : (A.filter fun x => ¬free131 x).card ≤ (S.filter fun x => ¬free131 x).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have ha := card_filter_add_card_filter_not (s := A) free131
  rw [Nat.sub_mul]
  change A.card ≤ (A.filter free131).card + _
  omega

end PaperB.Overlap107
#print axioms PaperB.Overlap107.loss131
