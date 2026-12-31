module
public import Probe68

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Smooth68
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Weight60 Trim59 Free45 Stable65
open Local56 Next57 Raise58 Independent44 Lift52 Rates49
open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
variable {C : Type*} [Fintype C] {G : Network V} {U : Finset V}
variable {σ : G.State C} {κ ℓ K J₀ j₀ C₀ b : ℝ} {h : ℕ}
variable (f : Pins50.Space G U σ → ℝ) (u b : ℝ)
variable (i : C) (t : Pins50.Space G U σ)

open Vacant67
variable {a k g T A₀ : ℝ}

theorem pass (hb : 4 ≤ b) (hw : ∀ x y, 0 ≤ Moment50.weights G U (Fintype.card C) ℓ x y)
    (p : Probe b ℓ C₀ J₀ j₀ a k g A₀ T G U σ i t) :
    Vacant67.Plan f u b i t ℓ C₀ J₀ j₀ a k g (A₀*Background54.charge f u b T ℓ i t) := by
  obtain ⟨z,H,p,q,β,η,hz,hz',hl,hH,hp,hq,hβ,hη,h₁,h₂,h₃,hA,hc,hf,e⟩ := p
  have hb' : 0 < b := by linarith
  have hd := dnn f u b i t hb' (w:=Flat V) (fun _ _ => zero_le_one)
  have he := enn f u b i t hb'
  have hn := dnn f u b i t hb' hw
  rw [charged f u b i t hb']
  by_cases hs : Background54.enough b T ℓ t i
  · rw [ite_eq_left hs,mul_zero]
    obtain ⟨B,R,δ,W,hW,hR,hδ,hr,hv⟩ := e hs
    refine ⟨z,H,p,q,β,η,B,hz,hz',hl,hH,hp,hq,⟨he,hn,hd⟩,h₁,h₂,h₃,?_,hc,Or.inr ⟨hf,hv⟩⟩
    have h' : 1/b ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hat (x : V) : Star53.act b t x ≤ 1/b :=
      one_div_le_one_div_of_le hb' (le_max_left _ _)
    rw [add_zero]
    exact charge_by hW hq hd he (averaged hb' (by positivity) h' hat f u hr) hR hδ
  rw [ite_eq_right hs]
  refine ⟨z,H,p,q,β,η,fun _ => True,hz,hz',hl,hH,hp,hq,⟨he,hn,hd⟩,h₁,h₂,h₃,?_,hc,
    Or.inr ⟨hf,fun _ n => (n trivial).elim⟩⟩
  exact le_add_of_nonneg_of_le (add_nonneg (mul_nonneg hβ he) (mul_nonneg hη hd))
    ((mul_le_mul_of_nonneg_left (full f u b i t hb' _ _) (by positivity : 0 ≤ 2050*q)).trans
      (mul_le_mul_of_nonneg_right hA he))
#print axioms pass

end Smooth68
