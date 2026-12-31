module
public import DropScale112
public import Iterate112

@[expose] public section

/-! The perturbed draw can drop mass on any set of cells. It need not
be obtained by removing whole rows or columns. The comparison requires
only pointwise domination after retaining the surviving mass. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d D : ℕ} {ℓ r p : ℝ} {t s : Cell q → ℝ}
    {I J U V : Finset (Fin q)}

theorem Scale.thinned112 (H : Scale D q ℓ r) (ht : Law t)
    (hd : d ≤ D) (hd' : D ≤ d+4)
    (hI : ∀ i ∈ I, |((q:ℝ)-1)*lineRow t i-1| ≤ tol q)
    (hJ : ∀ j ∈ J, |((q:ℝ)-1)*lineCol t j-1| ≤ tol q)
    (hU : U ⊆ I) (hV : V ⊆ J) (hc : I.card + J.card ≤ U.card + V.card + 8)
    (hs : Law s) (hp : 0 ≤ p) (hp' : p ≤ 24/(q:ℝ))
    (h : ∀ b, (1-p)*s b ≤ t b) :
    covChance111 s d U V ≤ (1+tol q/2)*covChance111 t d I J := by
  obtain ⟨N,hn,hn'⟩ := H.draw_number112
  obtain ⟨hm,he⟩ := H.avoid112 hd hn hp hp'
  have hm₀ : 0 ≤ 1-p := by linarith only [hm]
  have hm₁ : 1-p ≤ 1 := sub_le_self _ hp
  have hk := H.k_ge112
  have hk' := zero_le_one.trans hk
  have hdrops := H.drop112 ht hd hd' hI hJ
  have hU' : I \ (I \ U) = U := by
    ext i
    simp only [mem_sdiff]
    have h₀ : i ∈ U → i ∈ I := @hU i
    tauto
  have hV' : J \ (J \ V) = V := by
    ext i
    simp only [mem_sdiff]
    have h₀ : i ∈ V → i ∈ J := @hV i
    tauto
  have hn₀ : (I \ U).card + (J \ V).card ≤ 8 := by
    rw [card_sdiff_of_subset hU,card_sdiff_of_subset hV]
    have hi := card_le_card hU
    have hj := card_le_card hV
    omega
  have hdelete := hdrops.drop_many ht hk (I \ U) (J \ V)
  rw [hU',hV'] at hdelete
  have hbudget := H.block_price112 hd hn hn' hp hp'
  have hstart := success_exp111 hm₁ d N
  rw [sub_sub_cancel] at hstart
  have hpos : 0 < 1-exp ((d:ℝ)*p-N*((1-p)/2)) := by
    linarith only [he,H.tol_bounds.2.1]
  apply le_of_mul_le_mul_left _ hpos
  refine (mul_le_mul_of_nonneg_right hstart (cov_nn111 hs _ _ _)).trans ?_
  refine (cov_extra111 ht hs hm₀ hm₁ h U V (d+N) d).trans ?_
  refine ((hdrops.sub hU hV).more ht hk' N).trans ?_
  refine (mul_le_mul_of_nonneg_left hdelete (by positivity)).trans ?_
  rw [←mul_assoc,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (cov_nn111 ht _ _ _)
  rw [mul_comm _ (1+tol q/2)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk hn₀)
    (pow_nonneg (sq_nonneg _) N)).trans hbudget

def forbiddenMass112 (t : Cell q → ℝ) (F : Cell q → Prop) : ℝ :=
  ∑ b, if F b then t b else 0

def conditioned112 (t : Cell q → ℝ) (F : Cell q → Prop) (b : Cell q) : ℝ :=
  if F b then 0 else t b/(1-forbiddenMass112 t F)

theorem forbidden_nn112 (ht : Law t) (F : Cell q → Prop) : 0 ≤ forbiddenMass112 t F :=
  sum_nonneg fun b _ => ite_nonneg (ht.nn b) le_rfl

theorem conditioned_law112 (ht : Law t) (F : Cell q → Prop) (hp : forbiddenMass112 t F < 1) :
    Law (conditioned112 t F) ∧ ∀ b, (1-forbiddenMass112 t F)*conditioned112 t F b ≤ t b := by
  have h := sub_pos.mpr hp
  have he (b : Cell q) :
      (1-forbiddenMass112 t F)*conditioned112 t F b = t b - (if F b then t b else 0) := by
    by_cases hf : F b
    · simp [conditioned112,hf]
    simp [conditioned112,hf,mul_div_cancel₀ _ h.ne']
  refine ⟨⟨fun b => ite_nonneg le_rfl (div_nonneg (ht.nn _) h.le),?_⟩,?_⟩
  · apply mul_left_cancel₀ h.ne'
    rw [mul_sum,mul_one]
    simp_rw [he]
    rw [sum_sub_distrib,ht.total]
    rfl
  intro b
  rw [he]
  exact sub_le_self _ (ite_nonneg (ht.nn b) le_rfl)

theorem condition_chance112 (F : Cell q → Prop) (hp : forbiddenMass112 t F < 1)
    (E : (Fin d → Cell q) → Prop) :
    chance (fun z => E z ∧ ∀ i, ¬F (z i)) t =
      (1-forbiddenMass112 t F)^d * chance E (conditioned112 t F) := by
  have h := sub_pos.mpr hp
  unfold chance
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases hx : ∀ i, ¬F (z i)
  · have hs (i : Fin d) :
        conditioned112 t F (z i) = t (z i)/(1-forbiddenMass112 t F) := ite_eq_right (hx i)
    simp only [wordWeight,and_iff_left hx,hs,prod_div_distrib,prod_const,card_univ,
      Fintype.card_fin,mul_ite,mul_zero,mul_div_cancel₀ _ (pow_ne_zero _ h.ne')]
  obtain ⟨i,hi⟩ := not_forall.mp hx
  have hz : ∏ i, conditioned112 t F (z i) = 0 :=
    prod_eq_zero (mem_univ i) (ite_eq_left (not_not.mp hi))
  simp [wordWeight,hx,hz]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Scale.thinned112
#print axioms PaperB.Overlap107.conditioned_law112
#print axioms PaperB.Overlap107.condition_chance112
