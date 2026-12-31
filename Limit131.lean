module
public import Near131
public import Tail131
public import Sum131

@[expose] public section

/-! Convergence of the expected labelled systems for a planted pairing at a fixed positive balance tolerance. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Filter
variable {K : Type} [Fintype K] {d q : ℕ}

def floor131 (d q : ℕ) (ε a : ℝ) :=
  ∀ᶠ n in evenSizes115 d, ∀ h : Even (n*d),
    a ≤ exp (-((n:ℝ)*Draw84.rate d q)) * moment118 (deal125 h) q ε 1

theorem limit131 (hq : 3 ≤ q) (hd : q-1 ≤ d) (ρ : Equiv.Perm K)
    {ε a : ℝ} (ha : 0 < a) (hfloor : floor131 d q ε a) :
    Tendsto (average131 ρ d q ε) (evenSizes115 d) (nhds (value131 ρ d q)) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨U,hu,hc,hnear⟩ := near131 hq hd ρ (half_pos hη)
  let B := value131 ρ d q
  have htail := tail131 hq hd hu hc (Fintype.card K) B (η/2) a (half_pos hη) ha
  filter_upwards [even_eventually125 d,hfloor,hnear,htail] with n h hf he ht
  have hm := pos_of_mul_pos_right (ha.trans_le (hf h)) (exp_pos _).le
  let t := singleSet115 (Fin n) d q Uᶜ
  let L := (n:ℝ)^(Fintype.card K) * ((d:ℝ)*(d-1))^(Fintype.card K)
  have hL : 0 ≤ L := by
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    exact mul_nonneg (by positivity) (pow_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr hd')) _)
  rw [Real.dist_eq,total131 h]
  refine lt_of_le_of_lt (sum131 _ t (weight131 h ε) (term131 h ε ρ)
    (weight_nn131 h ε) (weight_sum131 h q ε hm) (half_pos hη).le hL ?_
    (fun f _ => crude131 h ε ρ f)) ?_
  · intro f hs ho
    simp only [singleSet115,mem_filter,mem_univ,true_and] at hs
    have hv := hs.1
    refine he h ε hm f hv ?_
    by_contra hnot
    apply ho
    simp only [t,singleSet115,mem_filter,mem_univ,true_and]
    exact ⟨hv,hnot⟩
  exact (add_lt_add_right (ht h ε (hf h)) (η/2)).trans_eq (add_halves η)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.limit131
