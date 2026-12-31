module
public import FarBR50

@[expose] public section

/-! Choose a common height for all the level tests. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 BandsBR50 ActivateBR50
namespace OptimizeBR50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w : V} {i j : ℤ}

lemma height (hl : 1 ≤ ℓ) (he : ℓ ≤ D) (hd : D ≤ d) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ d ∧ (k:ℝ)*ℓ ≤ 2*√(D*ℓ) ∧ D/k ≤ √(D*ℓ) := by
  have hp : 0 < ℓ := by linarith
  have hu : 0 < D := hp.trans_le he
  have hs : ℓ ≤ √(D*ℓ) := by
    rw [Real.le_sqrt hp.le (by positivity),sq]
    exact mul_le_mul_of_nonneg_right he hp.le
  have hr : √(D*ℓ) ≤ D := by
    rw [Real.sqrt_le_iff,sq]
    exact ⟨hu.le,mul_le_mul_of_nonneg_left he hu.le⟩
  let x := √(D*ℓ)/ℓ
  have hx : 1 ≤ x := (one_le_div hp).mpr hs
  have h₀ : x ≤ d := (div_le_self (by positivity) hl).trans (hr.trans hd)
  let k := ⌈x⌉₊
  have h₁ : 1 ≤ k := Nat.ceil_pos.mpr (by linarith : 0 < x)
  have h₂ : √(D*ℓ) ≤ k*ℓ := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  refine ⟨k,h₁,Nat.ceil_le.mpr h₀,?_,?_⟩
  · have h₃ : (k:ℝ) ≤ 2*x := by linarith [show (k:ℝ) < x+1 from Nat.ceil_lt_add_one (by linarith)]
    rw [show 2*√(D*ℓ) = 2*x*ℓ by unfold x;field_simp]
    exact mul_le_mul_of_nonneg_right h₃ hp.le
  rw [div_le_iff₀ (by positivity : 0 < (k:ℝ))]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg (D*ℓ)),Real.sq_sqrt (mul_nonneg hu.le hp.le)]

theorem bound (H : CodeBP50.event d ℓ G) (hd : 4 ≤ d)
    (hl : 1 ≤ ℓ) (hy : ∀ x, 0 ≤ y x) (hu : ∀ x, y x ≤ 1)
    (hD : RowBQ50.budget G y D) (he : ℓ ≤ D) (hs : D ≤ d) (u : V → ℝ) :
    -140000*√(D*ℓ)*total y u ≤
      form G (d/(Fintype.card V:ℝ)) (fun x => y x*u x) (fun x => y x*u x) := by
  obtain ⟨k,hk,hk',h₁,h₂⟩ := height hl he hs
  have hp : 0 ≤ ℓ := by linarith
  have hv : 0 ≤ total y u := sum_nonneg fun _ _ => mul_nonneg (hy _) (sq_nonneg _)
  have hb := RowBQ50.count H hd hp hy hu hD he
  have ht := SumBR50.bound (H k hk hk') hk hp hy hu hb u
  have hf := FarBR50.bound H hd hk hp hy hu hD he u
  have hw := SumBR50.triangle G (d/(Fintype.card V:ℝ)) y u
  linarith only [ht,hf,hw,mul_le_mul_of_nonneg_right h₁ hv,mul_le_mul_of_nonneg_right h₂ hv,
    mul_nonneg (sqrt_nonneg (D*ℓ)) hv]

end OptimizeBR50
#print axioms OptimizeBR50.bound
