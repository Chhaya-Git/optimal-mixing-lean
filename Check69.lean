module
public import Cut69

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Mean69
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Weight60 Trim59 Free45 Stable65
open Local56 Next57 Raise58 Independent44 Lift52 Rates49
open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
variable {C : Type*} [Fintype C] {G : Network V} {U : Finset V}
variable {σ : G.State C} {κ ℓ K J₀ j₀ C₀ b : ℝ} {h : ℕ}
open Vacant67 Smooth68
variable {a k g T A₀ v h₀ X₀ : ℝ}

def Check (b ℓ C₀ J₀ j₀ a k g A₀ T : ℝ)
    (n X₀ h₀ v ε : ℝ) :=
  let L := 1/b
  ∃ z H p q β η : ℝ,
    0 < z ∧ z ≤ 1 ∧ 2*L ≤ z^2 ∧ 1 ≤ H ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ β ∧ 0 ≤ η ∧
    z+2304*L^2+4*z+2050*p+β ≤ a ∧
    4*z+6*(z+152*L)+16*(p+q)*L*H ≤ k ∧
    η ≤ g ∧ 2050*q ≤ A₀ ∧
    Price ℓ C₀ (1024*ℓ) (70000*ℓ) 2 L (p+q) ∧
        (∃ v y, 0 < y ∧ j₀*L ≤ y^2 ∧ v+2*y ≤ p ∧
          Price ℓ C₀ (1024*ℓ) (70000*ℓ) 2 (L/H) v) ∧
    0 < T*ℓ ∧
    ∃ δ W u u' w r : ℝ,
      RampCost n (exp ℓ) L v ε X₀ h₀ (exp ℓ+1) δ W u u' ∧
      2050*q*(8*L*(exp ℓ+1)) ≤ W*η ∧ 2050*q*(4*L*δ^2*n) ≤ W*β ∧
      0 < w ∧ 0 < r ∧
      H ≤ r *((1/(T*ℓ))/(1+1/(T*ℓ))*exp (-((u+2+w)/(1-L)))) ∧
      3*r ≤ exp ℓ/n*(n/1024 -100*L*(u+2)*n/w^2) ∧
      100*exp ℓ*n + r*(2*2*n) ≤ (J₀-X₀)*r^2

variable {ε : ℝ}
theorem certify [Nonempty V]
    (h : Miss G (exp ℓ) (1/b) v ε)
    (hres : Centred45.residual G (exp ℓ))
    (hd : 10^12 ≤ exp ℓ) (hb : 4 ≤ b)
    (hdeg : ∀ x, ((G.nb x).card:ℝ) ≤ exp ℓ)
    (hx : (Uᶜ.card:ℝ) ≤ X₀) (hX : X₀ ≤ Fintype.card V /4096)
    (ht : Rare44.mass (RegularB50.triangle G) ≤ h₀) (hh : h₀ ≤ Fintype.card V/4096)
    (hc : Check b ℓ C₀ J₀ j₀ a k g A₀ T (Fintype.card V) X₀ h₀ v ε)
    (i : C) (t : Pins50.Space G U σ) :
    Probe b ℓ C₀ J₀ j₀ a k g A₀ T G U σ i t := by
  obtain ⟨z,H,p,q,β,η,hz,hz',hl,hH,hp,hq,hβ,hη,h₁,h₂,h₃,h₄,h₅,h₆,hT,
    δ,W,u,u',w,r,hc,h₇,h₈,hw,hr,h₉,h₁₀,h₁₁⟩ := hc
  refine ⟨z,H,p,q,β,η,hz,hz',hl,hH,hp,hq,hβ,hη,h₁,h₂,h₃,h₄,h₅,h₆,?_⟩
  intro he
  have hb' : 0 < b := by linarith
  have hm : 1/b < 1 := (div_lt_one hb').mpr (by linarith)
  have ha (x : V) : Star53.act b t x ≤ 1/b :=
    one_div_le_one_div_of_le hb' (le_max_left _ _)
  refine ⟨excessLevel (exp ℓ) b u,exp ℓ+1,δ,W,hc.1,h₇,h₈,
    cost_cut h (exp_pos _) hb' (by positivity) hm ha hx ht (size hdeg _) hc,?_⟩
  intro j hj
  have ha' := available (j:=j) hres hd (hx.trans hX) (ht.trans hh)
  exact enough_for_rich (exp_pos _) he ha' hj hw hr (by positivity) h₉ h₁₀
    (h₁₁.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hx _) (sq_nonneg _)))
#print axioms certify

end Mean69
