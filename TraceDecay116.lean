module
public import InitialTrace116
public import EigenIter116

@[expose] public section

/-! An explicit geometric estimate for the powers, including repeated
eigenvalues. No diagonalization or limiting spectral argument is needed. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Real
set_option maxHeartbeats 1600000
variable {d q : ℕ} {θ ℓ r : ℝ} {i j k l : Fin q}

theorem trace_decay116 (hq : 2 ≤ q) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (ha : |base116 q θ| ≤ b/2) (ht : |θ| ≤ b^2/2) (n : ℕ) (hn : 1 ≤ n) :
    |delta116 q θ n| ≤ ((q:ℝ)*(q-1:ℝ)*columnSize116 q)*b^n := by
  have h (i j : Fin q) (hij : i ≠ j) :
      |(trans116 q θ ^ n) (i,j) (i,j) - unit116 q| ≤ columnSize116 q * b^n := by
    obtain ⟨hf,hg,hk⟩ := init_size116 hq hb' (i,j)
    have hc : 0 ≤ columnSize116 q := by unfold columnSize116; positivity
    have hi := iter_entry116 hq hb hb' ha ht hc (init_total116 hij) hf hg hk n i j hij
    rwa [init_iter116 θ (i,j) n hij,Complex.norm_real,Real.norm_eq_abs] at hi
  rw [delta_sum116 hq θ hn]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (i : Fin q) :
      |∑ j ∈ univ.erase i, ((trans116 q θ ^ n) (i,j) (i,j) - unit116 q)| ≤
        ((q:ℝ)-1)*(columnSize116 q*b^n) := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (fun j hj => h i j (Ne.symm (mem_erase.mp hj).1))).trans_eq ?_)
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
  refine (sum_le_sum (fun i _ => hh i)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  ring

theorem Scale.transitions116 (H : Scale d q ℓ r) :
    0 < base116 q (theta116 d (q-1)) ∧
    0 < base116 q (theta116 d (q-1))+theta116 d (q-1) ∧
    |base116 q (theta116 d (q-1))| ≤ 4/q := by
  have hq : 3 ≤ q := by exact_mod_cast (show (3:ℝ) ≤ q by linarith only [H.many])
  have hd : q ≤ d := by exact_mod_cast (show (q:ℝ) ≤ d by linarith only [H.dp,H.qp])
  have hp : 0 < (q:ℝ)-1 := by linarith only [H.many]
  have ht := theta_neg116 (by omega : 2 ≤ q-1) (by omega : q-1 ≤ d)
  have hh := H.theta116_small.1.trans H.theta116_small.2
  have hs : (q:ℝ)*|theta116 d (q-1)| ≤ 3/100 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (abs_nonneg _)).trans hh
  rw [abs_of_neg ht] at hs
  have ha : 0 < base116 q (theta116 d (q-1)) :=
    div_pos (by linarith only [ht]) hp
  refine ⟨ha,?_,?_⟩
  · unfold base116
    rw [←neg_lt_iff_pos_add,lt_div_iff₀ hp]
    linarith only [ht,hs]
  rw [abs_of_pos ha,base116,div_le_div_iff₀ hp H.qp]
  linarith only [hs,H.many]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.trace_decay116
#print axioms PaperB.Overlap107.Scale.transitions116
