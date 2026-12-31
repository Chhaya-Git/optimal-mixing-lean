module
public import ProductR50

@[expose] public section

/-! An upper bound on exterior degree fails at few centres.
This is the only spectral input to the exposure argument. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 PlanE50
open EdgesT50 ExposeT50 MissT50 HolesT50
namespace DegreeR50
set_option maxHeartbeats 1500000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {T W : Finset V} {m M q : ℕ} {u p r z d H A R : ℝ} {v y : V} {s t : Sample V}

def gate (G : Network V) (T : Finset V) (q : ℕ) (d : ℝ) (v : V) :=
  ((G.nb v \ T).card:ℝ) ≤ d - d / Fintype.card V * T.card + q/10

omit [Fintype V] in
lemma count (S T : Finset V) :
    (∑ y ∈ S, ind (y ∉ T)) = ((S \ T).card:ℝ) := by
  have he : S.filter (fun y => y ∉ T) = S \ T := by ext; simp
  rw [show (∑ y ∈ S, ind (y ∉ T)) =
      ∑ y ∈ S, if y ∉ T then (1:ℝ) else 0 by apply sum_congr rfl; intros; simp [ind],
    ← sum_filter,he,sum_const,nsmul_eq_mul,mul_one]

variable [Nonempty V]

lemma average (T : Finset V) (d : ℝ) :
    d / Fintype.card V * (∑ y, ind (y ∉ T)) =
      d - d / Fintype.card V * T.card := by
  rw [count,card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ T),
    mul_sub,div_mul_cancel₀ _ (by positivity)]

theorem few (hd : 0 ≤ d) (hq : 0 < q) (hs : Centred45.residual G d)
    (h : 20000*d ≤ H*(q:ℝ)^2) (T : Finset V) :
    mass (fun v => ¬gate G T q d v) ≤ H * Fintype.card V / 2 := by
  let f y := ind (y ∉ T)
  have hdv (v : V) : ind (¬gate G T q d v)*((q:ℝ)/10)^2 ≤
      ((∑ y ∈ G.nb v, f y) - d / Fintype.card V * (∑ y, f y))^2 := by
    by_cases hg : gate G T q d v
    · rw [ind_neg (not_not.mpr hg),zero_mul]
      exact sq_nonneg _
    rw [ind_pos hg,one_mul]
    dsimp only [f]
    rw [average,count]
    unfold gate at hg
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hg]) _
  have h₁ := (sum_le_sum (s:=univ) fun v _ => hdv v).trans (hs f)
  rw [← sum_mul] at h₁
  have h₂ : (∑ y, f y ^ 2) ≤ Fintype.card V := by
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun y _ => ?_).trans_eq (by simp)
    dsimp [f,ind]
    split <;> norm_num
  apply le_of_mul_le_mul_right _ (show 0 < ((q:ℝ)/10)^2 by positivity)
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

end DegreeR50
#print axioms DegreeR50.few
