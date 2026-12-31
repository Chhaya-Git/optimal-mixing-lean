module
public import Peel130

@[expose] public section

/-! Uniform bounds on the probabilities of prescribed pairs, with a compatibility indicator. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

variable {I J K A : Type} [Fintype I] [Fintype K]

def agrees130 (R : A → A) (g : I → A) (t : K × Bool ↪ I) :=
  ∀ i, g (t (i,false)) = R (g (t (i,true)))

def choices130 (e : J × Bool ≃ I) (R : A → A) (g : I → A) : ℝ :=
  ((univ.filter fun σ : Equiv.Perm I => opp115 e R (g ∘ σ)).card:ℝ)

theorem sandwich130 (e : J × Bool ≃ I) {R : A → A} (hr : Function.Involutive R)
    (g : I → A) (t : K × Bool ↪ I) (hn : ∀ z, R (g z) ≠ g z)
    {L U : ℝ} (hl : 0 ≤ L)
    (hb : ∀ z, L + 2*Fintype.card K ≤ ((univ.filter fun w => g w = g z).card:ℝ) ∧
      ((univ.filter fun w => g w = g z).card:ℝ) ≤ U) :
    let m := ((conditioned130 e R g t).card:ℝ)
    let a := if agrees130 R g t then choices130 e R g else 0
    L^(Fintype.card K)*m ≤ a ∧ a ≤ U^(Fintype.card K)*m := by
  dsimp only
  by_cases hg : agrees130 R g t
  · rw [ite_eq_left hg]
    obtain ⟨f,hf,he⟩ := peel130 e hr g t hg (fun i hi => hn _ ((hg i).symm.trans hi))
    have hbound (i : K) : L ≤ f i ∧ (f i:ℝ) ≤ U := by
      obtain ⟨_,h₁,h₂⟩ := hf i
      have he' := Nat.cast_le (α := ℝ) |>.mpr h₂
      push_cast at he'
      exact ⟨by linarith only [he',(hb (t (i,false))).1],
        (Nat.cast_le.mpr h₁).trans (hb (t (i,false))).2⟩
    rw [choices130,he,Nat.cast_mul,Nat.cast_prod]
    have hlo : L^(Fintype.card K) ≤ ∏ i, (f i:ℝ) := by
      simpa using prod_le_prod₀ (s := (univ : Finset K)) (fun _ _ => hl)
        (fun i _ => (hbound i).1)
    have hup : (∏ i, (f i:ℝ)) ≤ U^(Fintype.card K) := by
      simpa using prod_le_prod₀ (s := (univ : Finset K)) (fun i _ => Nat.cast_nonneg (α := ℝ) (f i))
        (fun i _ => (hbound i).2)
    exact ⟨mul_le_mul_of_nonneg_right hlo (by positivity),
      mul_le_mul_of_nonneg_right hup (by positivity)⟩
  have he : conditioned130 e R g t = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro σ hσ
    simp only [conditioned130,mem_filter,mem_univ,true_and] at hσ
    obtain ⟨ho,hm⟩ := hσ
    apply hg
    intro i
    rw [←hm i]
    exact (opp_mate115 e σ hr g).mp ho _
  simp [he,hg]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.sandwich130
