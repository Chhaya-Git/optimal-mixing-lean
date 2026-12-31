module
public import Experiment118
public import Sandwich118

@[expose] public section

/-! Change from labelled configurations to independent uniform decorations. A weighted expectation is taken over all functions, with weight zero for invalid words. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {V C J : Type} [Fintype V] [Fintype C] [Fintype J] {d : ℕ}
  {E : C → (Fin d → C) → Prop} {μ : marked118 C d → ℝ} {W M R : ℝ}

def iid118 {A : Type} (μ : A → ℝ) (f : V → A) := ∏ v, μ (f v)

theorem iid_law118 {A : Type} [Fintype A] {p : A → ℝ} (h : Law p) :
    Law (iid118 (V:=V) p) := by
  refine ⟨fun f => prod_nonneg (fun i _ => h.nn _),?_⟩
  unfold iid118
  rw [←Fintype.prod_sum (fun _ : V => p)]
  exact prod_eq_one (fun _ _ => h.total)

theorem Experiment118.iid (H : Experiment118 E μ W) (f : V → marked118 C d) :
    W^Fintype.card V * iid118 μ f =
      if ∀ v, E (f v).1 (f v).2 then 1 else 0 := by
  by_cases h : ∀ v, E (f v).1 (f v).2
  · rw [ite_eq_left h,iid118,←card_univ,←prod_const,←prod_mul_distrib]
    exact prod_eq_one fun v _ => by
      rw [show μ (f v) = 1/W from H.flat _ _ (h v),mul_one_div,div_self H.pos.ne']
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨v,hv⟩ := h
  have hz : μ (f v) = 0 :=
    le_antisymm (le_of_not_gt fun hh => hv (H.legal _ _ hh)) (H.law.nn _)
  rw [iid118,prod_eq_zero (mem_univ v) hz,mul_zero]

theorem scale118 (e : J × Bool ≃ V × Fin d) (hW : 0 < W) (hM : 0 < M)
    (he : log W - d/2*log M = R) :
    exp (-(Fintype.card V:ℝ)*R) * W^(Fintype.card V) = M^(Fintype.card J) := by
  have h : (Fintype.card J:ℝ) * 2 = (Fintype.card V:ℝ) * d := by
    have h := Fintype.card_congr e
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin] at h
    exact_mod_cast h
  apply log_injOn_pos
  · rw [Set.mem_Ioi]; positivity
  · rw [Set.mem_Ioi]; positivity
  rw [log_mul (exp_pos _).ne' (pow_pos hW _).ne',log_exp,log_pow,log_pow,←he]
  linarith only [congrArg (fun t => t*log M) h]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.iid_law118
#print axioms PaperB.Overlap107.Experiment118.iid
#print axioms PaperB.Overlap107.scale118
