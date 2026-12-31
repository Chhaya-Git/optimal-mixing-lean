module
public import Ball121

@[expose] public section

/-! On the central ball the entropy deficit in the pairing weight costs
a bounded exponential. The original, untilted return estimate then suffices. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {C V J : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype J]
  {N : C → Finset C} {F : C → C → ℝ} {d : ℕ}
  {M D R : ℝ} {μ : marked118 C d → ℝ}

theorem norm_close121 {x : C → C → ℝ} (hcard : ∀ i, ((N i).card:ℝ) = D)
    (hm : M = (Fintype.card C:ℝ)*D) (hc : ∀ i j, j ∈ N i → |x i j| ≤ R) :
    normSq117 N x ≤ M*R^2 := by
  calc
    _ ≤ ∑ i, ∑ _j ∈ N i, R^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc i j hj) 2
    _ = _ := by rw [hm]; simp only [sum_const,nsmul_eq_mul,card_univ,hcard,mul_assoc]

def ballExponent121 (d : ℕ) (M : ℝ) :=
  (d:ℝ)/2 * ((1+1/(100*(d:ℝ)))*M*M/2)

theorem Model120.ball_upper121 (H : Model120 N F D M μ) (e : J × Bool ≃ V × Fin d)
    (hr : R ≤ radius117 d M) :
    ball121 V J N M R μ ≤ prefactor120 N d *
      exp ((Fintype.card V:ℝ)*R^2*ballExponent121 d M) *
      (√(Fintype.card V:ℝ) ^ Fintype.card (reps118 N) * returnMass119 V N μ) := by
  have hp : 0 < prefactor120 N d := exp_pos _
  have hM := H.mp
  unfold ball121 returnMass119
  simp only [mul_sum]
  refine sum_le_sum fun f _ => ?_
  have h0 := (iid_law118 H.law).nn f
  have hz : 0 ≤ (if returns118 N f then iid118 μ f else 0) := ite_nonneg h0 le_rfl
  split
  · rename_i hf
    rw [ite_eq_left hf.1]
    rcases h0.eq_or_lt with hzero | hpos
    · rw [←hzero,zero_mul,mul_zero,mul_zero]
    have hv : ∀ v i, (f v).2 i ∈ N (f v).1 := by
      intro v
      apply H.legal
      exact (H.law.nn _).lt_of_ne fun hh => hpos.ne' (prod_eq_zero (mem_univ v) hh.symm)
    have hre := (rev_iff118 H.dp H.symm H.loop f hv).mpr hf.1
    have hw := exp_weight120 e H.dp H.symm H.loop f hv hre H.mp
    have he := edge_cost120 H.dp H.card H.pos H.mp H.size f hv
      (fun i j hj => (hf.2 i j hj).le.trans hr)
    have hnorm := norm_close121 H.card H.size (fun i j hj => (hf.2 i j hj).le)
    have hx : (Fintype.card V:ℝ) * ((d:ℝ)/2 * (log M - entropy (emp115 (ports115 f)))) ≤
        (Fintype.card V:ℝ)*R^2*ballExponent121 d M := by
      calc
        _ ≤ (Fintype.card V:ℝ) * ((d:ℝ)/2 *
            ((1+1/(100*(d:ℝ)))*M*(M*R^2)/2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he.trans ?_)
            (by positivity)) (by positivity)
          gcongr
        _ = _ := by unfold ballExponent121; ring
    refine (mul_le_mul_of_nonneg_left hw h0).trans ?_
    unfold prefactor120
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr hx) (by positivity)) h0).trans_eq (by ring)
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hz)

theorem Model120.central_scaled (H : Model120 N F D M μ) (T : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
      (J × Bool ≃ V × Fin d) → ∀ R : ℝ, R ≤ radius117 d M →
        (Fintype.card V:ℝ)*R^2 ≤ T → ball121 V J N M R μ ≤ K := by
  obtain ⟨L,hL,hl⟩ := H.upper
  have hp : 0 < prefactor120 N d := exp_pos _
  have hk : 0 ≤ ballExponent121 d M := by
    have := H.mp
    unfold ballExponent121
    positivity
  refine ⟨prefactor120 N d * exp (T * ballExponent121 d M) * L, by positivity, ?_⟩
  intro V J _ _ _ e R hr hT
  have ht := hl μ H.law (fun p => by linarith only [H.law.nn p]) H.legal V
  refine (H.ball_upper121 e hr).trans ?_
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  gcongr

theorem Model120.central (H : Model120 N F D M μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
      (J × Bool ≃ V × Fin d) → ∀ R : ℝ, R ≤ radius117 d M →
        (Fintype.card V:ℝ)*R^2 ≤ 1 → ball121 V J N M R μ ≤ K :=
  H.central_scaled 1

end PaperB.Overlap107
#print axioms PaperB.Overlap107.norm_close121
#print axioms PaperB.Overlap107.Model120.ball_upper121
#print axioms PaperB.Overlap107.Model120.central_scaled
#print axioms PaperB.Overlap107.Model120.central
