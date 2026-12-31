module
public import MassPair111
public import Double111

@[expose] public section

/-! The two-label part of the covering comparison needed for small cells.
The comparison remains an explicit hypothesis here. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}

variable {t : Cell q → ℝ} {I J : Finset (Fin q)} {g h R : ℝ}

def DeletePair111 (d : ℕ) (I J : Finset (Fin q)) (t : Cell q → ℝ) (R : ℝ) : Prop :=
  ∀ A B : Finset (Fin q), A ⊆ I → B ⊆ J → A.card ≤ 2 → B.card ≤ 2 →
    0 < blockMass111 t A B ∧
    chance (d:=d) (cover111 (I \ A) (J \ B)) (blockLaw111 t A B) ≤
      R * chance (d:=d+2) (cover111 I J) t

theorem pairCard111 (i k : Fin q) : ({i,k} : Finset (Fin q)).card ≤ 2 := by
  by_cases he : i = k
  · simp [he]
  exact (card_pair he).le

theorem SmallLines111.prob (H : SmallLines111 d I J t g h) (ht : Law t)
    (b c : Cell q) (hA : {b.1,c.1} ⊆ I) (hB : {b.2,c.2} ⊆ J) :
    blockMass111 t {b.1,c.1} {b.2,c.2} ^ d ≤ tailCost111 q g h * pairWeight111 b c := by
  let A : Finset (Fin q) := {b.1,c.1}
  let B : Finset (Fin q) := {b.2,c.2}
  have h₁ := H.exclude hA hB (pairCard111 _ _) (pairCard111 _ _)
  calc
    _ ≤ exp ((d:ℝ)*(blockMass111 t A B-1)) := by
        rw [exp_nat_mul]
        exact pow_le_pow_left₀ (block_mass_bounds111 ht A B).1
          (by linarith only [Real.add_one_le_exp (blockMass111 t A B-1)]) d
    _ ≤ exp (4*h + 4*g - ((A.card:ℝ)+(B.card:ℝ))*log (q:ℝ)) := exp_le_exp.mpr h₁
    _ = _ := by
        rw [show 4*h + 4*g - ((A.card:ℝ)+(B.card:ℝ))*log (q:ℝ) =
              4*h + 4*g + (-(A.card:ℝ))*log (q:ℝ) + (-(B.card:ℝ))*log (q:ℝ) by ring,
            exp_add,exp_add]
        unfold A B
        rw [weight_axis111,weight_axis111]
        unfold tailCost111 pairWeight111
        ring

theorem abs_pattern111 (ht : Law t) (d : ℕ) (I J : Finset (Fin q)) (b c : Cell q) :
    |signedPattern111 d I J t b c| =
      chance (d:=d) (pattern111 I J {b.1,c.1} {b.2,c.2}) t := by
  have hs (i j : Fin q) : |sameSign111 i j| = 1 := by
    unfold sameSign111
    split <;> simp
  rw [signedPattern111,pairSign111,abs_mul,abs_mul,hs,hs,one_mul,one_mul,abs_of_nonneg]
  refine sum_nonneg fun z _ => ?_
  unfold wordWeight
  split
  · exact prod_nonneg fun _ _ => ht.nn _
  exact le_rfl

end PaperB.Overlap107
#print axioms PaperB.Overlap107.SmallLines111.prob
#print axioms PaperB.Overlap107.abs_pattern111
