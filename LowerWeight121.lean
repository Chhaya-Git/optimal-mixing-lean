module
public import Model120
public import Weight120

@[expose] public section

/-! Lower bound for the pairing ratio in a fixed neighbourhood of the
uniform edge distribution. Every allowed type has linearly many ports.
The entropy deficit can only increase the pairing weight. -/
noncomputable section
open scoped Classical Real
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1800000
variable {C V : Type} [Fintype C] [Fintype V] [Nonempty V]
  {N : C → Finset C} {F : C → C → ℝ} {d : ℕ}
  {M D : ℝ} {μ : marked118 C d → ℝ}

theorem Model120.ports_entropy_le121 (H : Model120 N F D M μ)
    (f : V → marked118 C d) (hv : ∀ v i, (f v).2 i ∈ N (f v).1) :
    entropy (emp115 (ports115 f)) ≤ log M := by
  let g (p : C × C) : ℝ := if p.2 ∈ N p.1 then 1 else 0
  have hg (p : C × C) : 0 ≤ g p := by unfold g; split <;> norm_num
  have hs : ∀ p, 0 < emp115 (ports115 f) p → 0 < g p := by
    rintro ⟨a,b⟩ ha
    by_cases h : b ∈ N a
    · simp [g,h]
    have hne (p : V × Fin d) : ports115 f p ≠ (a,b) := by
      intro hp
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      exact h (hv _ _)
    simp [emp115,hist115,hne] at ha
  have ht : (∑ p, g p) = M := by
    rw [Fintype.sum_prod_type,H.size]
    have hrow (a : C) : ∑ b, g (a,b) = D := by
      simp only [g,←sum_filter,show univ.filter (fun b => b ∈ N a) = N a by ext; simp,
        sum_const,nsmul_eq_mul,mul_one,H.card]
    simp only [hrow,sum_const,card_univ,nsmul_eq_mul]
  have hz (p : C × C) : log (g p) = 0 := by unfold g; split <;> simp
  simpa only [hz,mul_zero,sum_const_zero,add_zero,ht] using
    gibbs (ports_law115 f H.dp) hg hs

theorem near_count121 (hd : 0 < d) (hM : 0 < M) (f : V → marked118 C d)
    (hc : close117 N M (centre115 f) (words115 f) (1/(2*M))) (a b : C) (hb : b ∈ N a) :
    (Fintype.card V:ℝ) * ((d:ℝ)/(2*M)) ≤ (hist115 (ports115 f) (a,b):ℝ) := by
  have he := (abs_lt.mp (hc a b hb)).1
  rw [ports_shift120] at he
  have hlo : 1/(2*M) ≤ emp115 (ports115 f) (a,b) := by
    linarith only [he,show 1/M = 2*(1/(2*M)) by field_simp]
  rw [emp115,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    le_div_iff₀ (by positivity)] at hlo
  apply le_trans _ hlo
  exact le_of_eq (by ring)

theorem near_corr121 (hd : 0 < d) (hM : 0 < M) (f : V → marked118 C d)
    (hc : close117 N M (centre115 f) (words115 f) (1/(2*M))) (b : reps118 N) :
    log (Fintype.card V:ℝ) / 2 + log ((d:ℝ)/(2*M))/2 ≤
      corr120 (hist115 (ports115 f) b.val) := by
  have hh := log_le_log (by positivity) (near_count121 hd hM f hc b.val.1 b.val.2 b.property.1)
  rw [log_mul (by positivity) (by positivity)] at hh
  unfold corr120
  linarith only [hh,(rem_interval120 (hist115 (ports115 f) b.val)).1]

theorem Model120.lowerWeight (H : Model120 N F D M μ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V J : Type) [Fintype V] [Nonempty V] [Fintype J],
      (J × Bool ≃ V × Fin d) → ∀ f : V → marked118 C d,
      (∀ v i, (f v).2 i ∈ N (f v).1) → rev115 f →
      close117 N M (centre115 f) (words115 f) (1/(2*M)) →
      K * √(Fintype.card V:ℝ) ^ Fintype.card (reps118 N) ≤
        M ^ Fintype.card J * weight118 J N f := by
  refine ⟨exp ((Fintype.card (reps118 N):ℝ) * (log ((d:ℝ)/(2*M))/2) -
    log 2/2 - 1),exp_pos _,?_⟩
  intro V J _ _ _ e f hv hr hc
  have hs := sum_le_sum (s:=univ) fun b _ => near_corr121 H.dp H.mp f hc b
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  have he := mul_nonneg (show 0 ≤ (Fintype.card J:ℝ) by positivity)
    (sub_nonneg.mpr (H.ports_entropy_le121 f hv))
  apply (log_le_log_iff (by positivity)
    (mul_pos (pow_pos H.mp (Fintype.card J)) (weight_pos120 J N f))).mp
  rw [log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow,log_sqrt (by positivity),
    weight_log120 e H.dp H.symm H.loop f hv hr H.mp]
  linarith only [he,hs,(rem_interval120 (Fintype.card J)).1,
    (rem_interval120 (2*Fintype.card J)).2]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.Model120.ports_entropy_le121
#print axioms PaperB.Overlap107.near_count121
#print axioms PaperB.Overlap107.near_corr121
#print axioms PaperB.Overlap107.Model120.lowerWeight
