module
public import Main119

@[expose] public section

/-! A grid cube about the trivial character. Each coordinate has at
least √n choices. Its normalized mass cancels the Fourier scaling. -/
noncomputable section
open scoped Classical Real
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1600000

theorem cube122 (B : Type) [Fintype B] {K n m : ℕ} (hK : 0 < K)
    (hn : 0 < n) (hm : m = K*n) :
    ∃ T : Finset (B → Fin m), (√(n:ℝ)) ^ Fintype.card B ≤ (T.card:ℝ) ∧
      ∀ a ∈ T, ‖fun i => arc119 (a i)‖ ≤ 2*Real.pi/((K:ℝ)*√(n:ℝ)) := by
  let L := ⌈√(n:ℝ)⌉₊
  have hL : L ≤ m := by
    refine le_trans (b:=n) (Nat.ceil_le.mpr ?_) ?_
    · exact Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ n from hn)))
    rw [hm]
    exact Nat.le_mul_of_pos_left n hK
  let E : (B → Fin L) ↪ (B → Fin m) :=
    ⟨fun a i => ⟨(a i).val,(a i).isLt.trans_le hL⟩,
      fun a b h => funext fun i => Fin.ext (congrArg (fun u : Fin m => u.val) (congrFun h i))⟩
  refine ⟨univ.map E,?_,?_⟩
  · rw [card_map,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (Nat.le_ceil _) _
  intro a ha
  obtain ⟨b,_,rfl⟩ := mem_map.mp ha
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs,arc_abs119]
  have hi : ((E b i).val:ℝ) < √(n:ℝ) := Nat.lt_ceil.mp (b i).isLt
  have hmin : ((min (E b i).val (m-(E b i).val):ℕ):ℝ) ≤ √(n:ℝ) :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans hi.le
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmin (by positivity)) (by positivity)) ?_
  apply le_of_eq
  rw [hm,Nat.cast_mul]
  have he : (√(n:ℝ))^2 = (n:ℝ) := sq_sqrt (by positivity)
  field_simp
  linarith only [he]

theorem cube_mass122 {B : Type} [Fintype B] [DecidableEq B] {K n m : ℕ} (hK : 0 < K)
    (hn : 0 < n) (hm : m = K*n) (T : Finset (B → Fin m))
    (ht : (√(n:ℝ)) ^ Fintype.card B ≤ (T.card:ℝ)) :
    1/(4*(K:ℝ)^Fintype.card B) ≤ √(n:ℝ) ^ Fintype.card B *
      ((∑ a : B → Fin m, if a ∈ T then (1:ℝ)/4 else 0) / (m:ℝ)^Fintype.card B) := by
  rw [←sum_filter,show univ.filter (fun a => a ∈ T) = T by ext; simp,
    sum_const,nsmul_eq_mul,show (m:ℝ) = (K:ℝ)*n by exact_mod_cast hm,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by norm_num))
      (by positivity)) (by positivity))
  apply le_of_eq
  rw [←mul_div_assoc,←mul_assoc,←mul_pow,mul_self_sqrt (by positivity)]
  field_simp

end PaperB.Overlap107
#print axioms PaperB.Overlap107.cube122
#print axioms PaperB.Overlap107.cube_mass122
