module
public import Main134

@[expose] public section

/-! Positive powers of the centered transition restricted to directed
links coincide with the original powers minus the uniform projection.
Their traces are precisely the cycle biases. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Matrix Finset
set_option maxHeartbeats 1600000
variable {q : ℕ}

theorem link_card135 (hq : 2 ≤ q) :
    (Fintype.card (oriented134 (@oneN117 q)):ℝ) = (q:ℝ)*((q:ℝ)-1) := by
  let g (p : Cell q) : ℝ := if p.2 = p.1 then 0 else 1
  have hg (i : oriented134 (@oneN117 q)) : g (edge134 oneN117 i) = 1 :=
    ite_eq_right ((one_mem117 _ _).mp (edge_allowed134 one_sym117 i))
  have hj (i : Fin q) : (∑ j, g (i,j)) = (q:ℝ)-1 := by
    rw [←add_sum_erase _ _ (mem_univ i),show g (i,i) = 0 by simp [g],zero_add]
    rw [sum_congr rfl (fun j hj => show g (i,j) = 1 from ite_eq_right (mem_erase.mp hj).1)]
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
  have he := sum_edge134 g (fun i => by simp [g])
  rw [Fintype.sum_prod_type] at he
  simpa only [hg,hj,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using he

theorem transfer_pow135 (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) (i j : oriented134 (@oneN117 q)) :
    (transfer134 oneN117 (jump116 θ)^n) i j =
    (trans116 q θ ^ n) (edge134 oneN117 i) (edge134 oneN117 j) := by
  induction n, hn using Nat.le_induction generalizing i j with
  | base => rw [pow_one,pow_one,one_link134]
  | succ n hn ih =>
    rw [pow_succ,Matrix.mul_apply,pow_succ,Matrix.mul_apply]
    simp_rw [ih,one_link134]
    exact sum_edge134 (fun b => (trans116 q θ ^ n) (edge134 oneN117 i) b *
      trans116 q θ b (edge134 oneN117 j)) (fun k => by rw [diagonal116,mul_zero])

theorem centered_pow135 (hq : 2 ≤ q) (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    kernel134 q θ ^ n =
    transfer134 (@oneN117 q) (jump116 θ) ^ n - uniform134 _ := by
  have hn' : Nonempty (oriented134 (@oneN117 q)) := by
    apply Fintype.card_pos_iff.mp
    have h : (2:ℝ) ≤ q := by exact_mod_cast hq
    have h' : (0:ℝ) < Fintype.card (oriented134 (@oneN117 q)) := by
      rw [link_card135 hq]
      exact mul_pos (by linarith) (by linarith)
    exact_mod_cast h'
  have hu (m : ℕ) :
      (transfer134 (@oneN117 q) (jump116 θ)) ^ m * uniform134 _ = uniform134 _ := by
    induction m with
    | zero => rw [pow_zero,one_mul]
    | succ m ih => rw [pow_succ,Matrix.mul_assoc,right134,ih]
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one,pow_one,kernel134]
  | succ n _ ih =>
    rw [pow_succ,ih,kernel134,pow_succ,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      hu,left134,uniform_sq134,sub_self,sub_zero]

theorem kernel_pow135 (hq : 2 ≤ q) (θ : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (i j : oriented134 (@oneN117 q)) :
    (kernel134 q θ ^ n) i j =
    (trans116 q θ ^ n) (edge134 oneN117 i) (edge134 oneN117 j) - unit116 q := by
  rw [centered_pow135 hq θ hn,Matrix.sub_apply,transfer_pow135 θ hn,
    uniform134,Matrix.of_apply,link_card135 hq,unit116]

theorem kernel_trace135 (hq : 2 ≤ q) (θ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (kernel134 q θ ^ n).trace = delta116 q θ n := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (q:ℝ)*((q:ℝ)-1) ≠ 0 :=
    (mul_pos (by linarith) (by linarith)).ne'
  change (∑ i, (kernel134 q θ ^ n) i i) = (∑ p, (trans116 q θ ^ n) p p) - 1
  simp_rw [kernel_pow135 hq θ hn]
  rw [sum_sub_distrib,sum_edge134 (fun p => (trans116 q θ ^ n) p p)
    (fun i => diag_pow116 θ hn i _),sum_const,card_univ,nsmul_eq_mul,
    link_card135 hq,unit116,mul_div_cancel₀ _ hp]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.link_card135
#print axioms PaperB.Overlap107.transfer_pow135
#print axioms PaperB.Overlap107.centered_pow135
#print axioms PaperB.Overlap107.kernel_pow135
#print axioms PaperB.Overlap107.kernel_trace135
