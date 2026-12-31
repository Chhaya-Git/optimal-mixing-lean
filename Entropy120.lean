module
public import Multiplicity120

@[expose] public section

/-! The entropy of a reversible empirical port table, expressed
through the multiplicities of the undirected types. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {C V J : Type} [Fintype C] [Fintype V] [Fintype J]
  {d : ℕ} {N : C → Finset C}

theorem half_card120 (e : J × Bool ≃ V × Fin d) :
    Fintype.card (V × Fin d) = 2 * Fintype.card J := by
  rw [←Fintype.card_congr e,Fintype.card_prod,Fintype.card_bool,mul_comm]

theorem half_entropy120 [Nonempty V] (e : J × Bool ≃ V × Fin d) (hd : 0 < d)
    (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    (f : V → C × (Fin d → C)) (hv : ∀ v i, (f v).2 i ∈ N (f v).1) (hr : rev115 f) :
    (Fintype.card J:ℝ) * entropy (emp115 (ports115 f)) =
      (Fintype.card J:ℝ) * Real.log (2*(Fintype.card J:ℝ)) -
      ∑ b : reps118 N, (hist115 (ports115 f) b.val:ℝ) * Real.log (hist115 (ports115 f) b.val:ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let M := 2*(Fintype.card J:ℝ)
  have hc : (Fintype.card (V × Fin d):ℝ) = M := by unfold M; exact_mod_cast half_card120 e
  have hp : 0 < M := hc ▸ (by positivity : 0 < (Fintype.card (V × Fin d):ℝ))
  let g (n : ℕ) := (n:ℝ)/M*log ((n:ℝ)/M)
  have he (n : ℕ) : -(M*g n) = (n:ℝ)*log M - n*log n := by
    by_cases h : n = 0
    · simp [h,g]
    unfold g
    rw [←mul_assoc,mul_div_cancel₀ _ hp.ne',log_div (by positivity) hp.ne']
    ring
  have hm : (∑ b : reps118 N, (hist115 (ports115 f) b.val:ℝ)) = Fintype.card J := by
    exact_mod_cast mult120 e hd hs hn f hv hr
  have ht := sum_pair120 e hd hs hn f hv hr g (by simp [g])
  unfold entropy emp115
  rw [hc,ht,mul_neg,←mul_assoc,mul_comm (Fintype.card J:ℝ) 2,mul_sum,←sum_neg_distrib]
  unfold M at he
  simp_rw [he]
  rw [sum_sub_distrib,←sum_mul,hm]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.half_card120
#print axioms PaperB.Overlap107.half_entropy120
