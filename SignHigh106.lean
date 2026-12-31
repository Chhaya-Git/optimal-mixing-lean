module
public import SignHighPlan106

@[expose] public section

/-! All backgrounds use a common price, so the signed comparison
needs neither an empirical bound nor a restriction on the test function. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Rates49 Moment50 Lift52
namespace HighSign106
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {U : Finset V} {σ : G.State C} {ℓ κ J₀ j₀ : ℝ}

/-- A local-only specialization of the transfer in Budget52. -/
theorem sum_local {L : V → Finset C} (f : LState G L → ℝ)
    {w : V → V → ℝ} {u a k c α : ℝ}
    (hn : ∀ x y, 0 ≤ w x y) (hu : 1 ≤ u)
    (ha : 0 ≤ a) (hk : 0 ≤ k) (h₁ : a ≤ c/2) (h₂ : k*2 ≤ α/2)
    (hp : Per f u u a k 0 w (fun _ _ => 0)) :
    signedBound u c α f w := by
  obtain ⟨hJ,hE,hH⟩ := Lift52.lift f hu le_rfl (le_refl (2:ℝ)) (by linarith) w hn
  have hsum := sum_nonneg (s:=univ) (fun i _ => sum_nonneg (s:=univ) (fun t _ =>
    mul_nonneg (residual_nn (by linarith : 0 < u) i t) (hp i t)))
  simp only [zero_mul,add_zero,mul_add,sum_add_distrib] at hsum
  simp_rw [mul_left_comm (residual _ _ _) a, mul_left_comm (residual _ _ _) k,
    ← mul_sum] at hsum
  rw [hJ] at hsum
  unfold signedBound
  linarith only [hsum, mul_le_mul_of_nonneg_left hE ha, mul_le_mul_of_nonneg_left hH hk,
    mul_le_mul_of_nonneg_right h₁ (Graph49.energy_nn u f),
    mul_le_mul_of_nonneg_right h₂ (deriv_nn u f w hn)]

variable [Nonempty V]
variable (f : Pins50.Space G U σ → ℝ) (hl : 1 ≤ ℓ) (hk : 10^48 ≤ κ)
    (H : GeometryG50.bounded G 5) (hs : GeometryG50.simple G)
    (hw : ∀ x y, 0 ≤ Moment50.weights G U (Fintype.card C) ℓ x y)
    (lower : CutsC50.Lower G ℓ 1024) (upper : UpperX50.Upper G ℓ 1024)
    (sp : Join66.Spatial G ℓ 140000 J₀ j₀) (spec : Centred45.residual G (exp ℓ))
include hl hk H hs hw lower upper sp spec

theorem per :
    Lift52.Per f (κ*ℓ) (κ*ℓ) (3000*(1/10^14)) (100*(1/10^14)) 0
      (Moment50.weights G U (Fintype.card C) ℓ) (fun _ _ => 0) := by
  have h := scale hl hk
  refine Pale61.per _ _ _ (by linarith only [h]) ?_
  intro i t
  exact SignJoin103.site f _ _ i t H hs hl hw lower upper sp spec h
    (SignVacant103.apply_plan f _ _ i t spec h (plan f hw i t hl hk))

theorem budget (δ p : ℝ) :
    Lift52.Budget f (κ*ℓ) (1/10^10) (1/100) δ p (Moment50.weights G U (Fintype.card C) ℓ) := by
  have h := scale hl hk
  refine ⟨κ*ℓ,2,3000*(1/10^14),100*(1/10^14),0,0,fun _ _ => 0,
    by linarith only [h],le_rfl,le_rfl,by linarith only [h],by positivity,by positivity,
    le_rfl,?_,?_,?_,per f hl hk H hs hw lower upper sp spec⟩
  · norm_num
  · norm_num
  · simp

theorem signed :
    Moment50.signedBound (κ*ℓ) (1/10^10) (1/100) f
      (Moment50.weights G U (Fintype.card C) ℓ) :=
  sum_local f hw (by linarith only [scale hl hk]) (by positivity) (by positivity)
    (by norm_num) (by norm_num) (per f hl hk H hs hw lower upper sp spec)

end HighSign106
#print axioms HighSign106.sum_local
#print axioms HighSign106.per
#print axioms HighSign106.budget
#print axioms HighSign106.signed
