module
public import Main73

@[expose] public section

/-! At the empty prescription the cutoff and high-energy estimates
give a degree-independent gap before the discrete-time factor. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open Explicit72
namespace PaperB.Network
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {n d : ℕ} {ℓ : ℝ}

lemma penalty103 (H : ScopeH50.Data n d ℓ) (hs : (d:ℝ)^6 ≤ n) :
    1 / (2*10^10) ≤ (1/10^10) /
      (1 + (20 * √(exp ℓ)/(10000*ℓ)+1/10^10)/Allowance50.cutoff n (exp ℓ) ℓ) := by
  have hd := H.hd
  have hl := H.hℓ
  have hn := H.hn
  rw [H.log]
  have hi := Explicit72.one H hs
  have he : 1 ≤ (steps n d ℓ:ℝ) := by
    exact_mod_cast (show 1 ≤ steps n d ℓ by unfold steps; omega)
  have hb : (20 * √(d:ℝ)/(10000*ℓ)+1/10^10)/Allowance50.cutoff n d ℓ ≤ 1 :=
    le_trans (le_mul_of_one_le_right (by unfold Allowance50.cutoff; positivity) he) hi
  rw [le_div_iff₀ (by unfold Allowance50.cutoff; positivity)]
  linarith only [hb]

theorem gap103 [Nonempty V] [Nonempty (G.State C)] {w : V → V → ℝ} {m : ℕ}
    (H : ScopeH50.Data (Fintype.card V) d ℓ) (hs : (d:ℝ)^6 ≤ Fintype.card V)
    (conn : ∀ i j : G.State C, Relation.ReflTransGen (G.move univ) i j)
    (hw : feasible G.near univ m w)
    (hlo : Fibre.lowTest G.uniform (G.siteLaw C (10000*ℓ)) univ (G.pin univ) w
      (1/10^10) (Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ))
    (hhi : Fibre.lower G.uniform (G.siteLaw C (10000*ℓ)) univ (G.pin univ) w
      (20*√(exp ℓ)/(10000*ℓ))) :
    Walk.Accuracy.gap G.uniform (G.siteLaw C (10000*ℓ)) (1/(2*10^10)) := by
  have hl := H.hℓ
  have hn := H.hn
  have hc : (0:ℝ) < 1/10^10 := by norm_num
  have hm := Fibre.moment_of_lower G.uniform_pos hc
    (by unfold Allowance50.cutoff; positivity) (by positivity)
    (G.compatible (10000*ℓ) univ) hw hlo hhi
  have test := gap_of_moment G.uniform_pos G.uniform_sum (G.commute _) (by rw [G.edge_eq]; exact conn)
    hc (by unfold Allowance50.cutoff; positivity) hm
  intro f hf
  exact le_trans (mul_le_mul_of_nonneg_right (penalty103 H hs)
    (Chain.mass_nn _ G.uniform_pos f)) (test f hf)

end PaperB.Network
#print axioms PaperB.Network.penalty103
#print axioms PaperB.Network.gap103
