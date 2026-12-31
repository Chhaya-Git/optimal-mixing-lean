module
public import Resolve105
public import Margin45
public import Shrink45

@[expose] public section

noncomputable section
open scoped Classical
namespace High105
open Real Finset PaperB Independent44 Boundary44 Spectral45
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {L : V → Finset C} {ℓ b : ℝ}

omit [Fintype C] in
/-- At depth zero the retained region consists of exactly the first level. -/
theorem first_level (s : LState G L) (x : V) :
    region G L ℓ b x s ↔
      2 * Size45.D ℓ < ((G.nb x).filter (Frame45.short L b s)).card := by
  constructor
  · rintro ⟨i,hi,hj,h⟩
    obtain rfl : i = 1 := by omega
    exact h
  · exact fun h => ⟨1,le_rfl,le_rfl,h⟩

theorem safe (H : Frame G L ℓ b) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
    (hem : empirical G L ℓ b) (s : LState G L) :
    Test G L ℓ b s := by
  obtain ⟨hd,hD,_⟩ := Resolve45.constants H.min
  obtain ⟨big,b₁,b₂⟩ := Margin45.margins H.min hn
  have hl : 1 ≤ ℓ := by linarith only [H.min]
  have hs : ((univ.filter (Frame45.short L b s)).card : ℝ) ≤
      2 * (Fintype.card V : ℝ) / ℓ^10 + (1 + exp ℓ)^3 := by
    rw [← Rare44.mass_eq_card]
    have hℓ : 0 < ℓ := by linarith
    refine (hem s).trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hl (by decide : 10 ≤ 16))).trans ?_)
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity))
      (le_add_of_nonneg_right (by positivity))
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have ht := Shrink45.step G (Frame45.short L b s) (exp ℓ) (Size45.D ℓ) hd hD big
    ((mul_le_mul_of_nonneg_left hs (by positivity)).trans b₁) he
  refine Spectral45.contract G (fun y => region G L ℓ b y s)
    (exp ℓ) (Size45.D ℓ) hd hD big ?_ hb
  simp only [first_level]
  refine (mul_le_mul_of_nonneg_left (ht.trans hs) (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (100:ℝ) ≤ 500) (exp_pos _).le) (by positivity)).trans b₂

end High105

#print axioms High105.first_level
#print axioms High105.safe
