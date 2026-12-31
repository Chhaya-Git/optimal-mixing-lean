module
public import RealBQ50

@[expose] public section

/-! The degree condition controls the weighted mass and the absolute row sums. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50
namespace RowBQ50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r x D A B L z : ℝ}

def budget (G : Network V) (y : V → ℝ) (D : ℝ) :=
  ∀ x, 0 < y x → ∑ z ∈ G.nb x, y z ≤ D

lemma adjacency (hy : ∀ x, 0 ≤ y x) (hD : budget G y D) :
    -D*∑ x, y x ≤ Star53.edges G (fun i j => -y i*y j) := by
  rw [Star53.edges,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  rcases (hy i).eq_or_lt with he|he
  · simp [← he]
  linarith only [mul_le_mul_of_nonneg_left (hD i he) he.le]

lemma count (H : CodeBP50.event d ℓ G) (hd : 4 ≤ d) (hl : 0 ≤ ℓ)
    (hy : ∀ x, 0 ≤ y x) (hu : ∀ x, y x ≤ 1) (hD : budget G y D) (he : ℓ ≤ D) :
    (d/(Fintype.card V:ℝ))*(∑ x, y x) ≤ 10000*D := by
  have hp (i : V) : |-y i| ≤ 1 := by rw [abs_neg,abs_of_nonneg (hy i)];exact hu i
  have ht := RealBQ50.weighted hl (by decide : 1 ≤ 4) (H 4 (by decide) hd)
    (p:=fun i => -y i) (u:=fun _ => 1) hp hy hu (by norm_num) (by norm_num)
  have hm : mass (fun i => -y i) = ∑ x, y x := sum_congr rfl (fun i _ => by
    rw [abs_neg,abs_of_nonneg (hy i)])
  rw [hm,FormBO50.decompose,sum_neg_distrib] at ht
  simp only [one_pow,mul_one,Nat.cast_ofNat,cost] at ht
  have hs : 0 ≤ ∑ x, y x := sum_nonneg fun i _ => hy i
  rcases hs.eq_or_lt with hs|hs
  · rw [← hs,mul_zero];linarith
  apply le_of_mul_le_mul_right _ hs
  linarith only [ht,adjacency hy hD,mul_le_mul_of_nonneg_right he hs.le,
    mul_nonneg hl hs.le]

omit [Fintype V] in
lemma symmetric (G : Network V) (r : ℝ) (i j : V) : matrix G r i j = matrix G r j i := by
  simp only [matrix,G.sym i j]

lemma absolute (H : CodeBP50.event d ℓ G) (hd : 4 ≤ d) (hl : 0 ≤ ℓ)
    (hy : ∀ x, 0 ≤ y x) (hu : ∀ x, y x ≤ 1) (hD : budget G y D) (he : ℓ ≤ D)
    (i : V) (hi : 0 < y i) :
    ∑ j, |matrix G (d/(Fintype.card V:ℝ)) j i| * y j ≤ 10001*D := by
  let r := (d/(Fintype.card V:ℝ))
  have h (j : V) :
      |matrix G r j i| * y j ≤ (if j ∈ G.nb i then y j else 0) + r*y j := by
    rw [symmetric,matrix]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (hy j)).trans_eq ?_
    rw [abs_of_nonneg (by unfold r; positivity : 0 ≤ r)]
    split <;> simp [add_mul]
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  rw [sum_add_distrib,Fintype.sum_ite_mem,← mul_sum]
  exact (add_le_add (hD i hi) (count H hd hl hy hu hD he)).trans_eq (by ring)

end RowBQ50
#print axioms RowBQ50.absolute
