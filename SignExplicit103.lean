module
public import Inputs72

@[expose] public section

/-! At directed deletion cost ten, three allowances change. The local
activity bound needs 10L ≤ z², the two spectral prices use 10, and the
centre calculation charges 20n for the two orientations. The original
parameters in Explicit72 still satisfy these stronger inequalities.
Adapted from Check69, Scalar69 and the numerical estimates of input 72. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace SignMean103
open Mean69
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
    0 < z ∧ z ≤ 1 ∧ 10*L ≤ z^2 ∧ 1 ≤ H ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ β ∧ 0 ≤ η ∧
    z+2304*L^2+4*z+2050*p+β ≤ a ∧
    4*z+6*(z+152*L)+16*(p+q)*L*H ≤ k ∧
    η ≤ g ∧ 2050*q ≤ A₀ ∧
    Price ℓ C₀ (1024*ℓ) (70000*ℓ) 10 L (p+q) ∧
        (∃ v y, 0 < y ∧ j₀*L ≤ y^2 ∧ v+2*y ≤ p ∧
          Price ℓ C₀ (1024*ℓ) (70000*ℓ) 10 (L/H) v) ∧
    0 < T*ℓ ∧
    ∃ δ W u u' w r : ℝ,
      RampCost n (exp ℓ) L v ε X₀ h₀ (exp ℓ+1) δ W u u' ∧
      2050*q*(8*L*(exp ℓ+1)) ≤ W*η ∧ 2050*q*(4*L*δ^2*n) ≤ W*β ∧
      0 < w ∧ 0 < r ∧
      H ≤ r *((1/(T*ℓ))/(1+1/(T*ℓ))*exp (-((u+2+w)/(1-L)))) ∧
      3*r ≤ exp ℓ/n*(n/1024 -100*L*(u+2)*n/w^2) ∧
      100*exp ℓ*n + r*(2*10*n) ≤ (J₀-X₀)*r^2

def Scalars (R T ℓ κ c α δ C₀ J₀ j₀ n X₀ h₀ b v ε : ℝ) :=
  let u := κ*ℓ
  let p := Lift52.price ℓ κ
    ∃ W a k z A₀ : ℝ,
      4 ≤ b ∧ b ≤ u ∧ b ≤ T*ℓ ∧ R*(1+b) ≤ ℓ ∧ 2 ≤ W ∧ u ≤ W*b ∧
      0 ≤ a ∧ 0 ≤ k ∧ 0 ≤ z ∧ 0 ≤ A₀ ∧
      a + A₀*(8/ℓ) + z*W*64*(δ/2+p) ≤ c/2 ∧ k*W ≤ α/2 ∧
      Check b ℓ C₀ J₀ j₀ a k z A₀ T n X₀ h₀ v ε





end SignMean103
end
noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace SignExplicit103
open Explicit72
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open ScopeH50 Stable65 Mean69 Scale71
variable {n d ℓ A r v ε L T b X : ℝ}


theorem price (hl : 1 ≤ ℓ) (h : 0 ≤ L) (hr : 0 < r)
    (h₁ : 10^18*ℓ*L ≤ r) (h₂ : 10^18*ℓ*L ≤ r^2) :
    Stable65.Price ℓ 140000 (1024*ℓ) (70000*ℓ) 10 L r := by
  have he : 0 < ℓ := by linarith
  refine ⟨r/5,r/5,r/5,by positivity,by positivity,by positivity,?_,?_,?_,by linarith⟩
  · linarith only [h₂,sq_nonneg r]
  · have h₃ : L ≤ ℓ*L := le_mul_of_one_le_left h hl
    have h₄ := pow_le_pow_left₀ (by positivity) h₁ 2
    have h₅ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ ℓ*L by positivity)
    have h₆ := pow_le_pow_left₀ h h₃ 2
    linarith only [h₂,h₃,h₄,h₅,h₆,sq_nonneg r]
  have h₄ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₅ := mul_le_mul_of_nonneg_right hl (show 0 ≤ ℓ*L^2 by positivity)
  linarith only [h₂,h₄,h₅,sq_nonneg r]

section
variable (h : Giant A ℓ)
include h

lemma ten : 10*(A/ℓ) ≤ (1/A^7)^2 := by
  have ha := h.apos
  have hl := h.pos
  field_simp
  linarith only [h.ample (by decide : 15 < 100),hl]

lemma majorPrice : Stable65.Price ℓ 140000 (1024*ℓ) (70000*ℓ) 10 (A/ℓ)
    (1/A^6 + A^2) := by
  have ha := h.apos
  have hl := h.pos
  have g : A^2 ≤ 1/A^6+A^2 := by linarith only [show 0 < 1/A^6 by positivity]
  apply SignExplicit103.price h.hl (by positivity) (by positivity) (h.basic.trans g)
  refine h.basic.trans ?_
  exact g.trans (le_self_pow₀ ((one_le_pow₀ h.major).trans g) (by decide))

lemma minorPrice : Stable65.Price ℓ 140000 (1024*ℓ) (70000*ℓ) 10 (A/ℓ/A^30)
    (1/A^7) := by
  have ha := h.apos
  have hl := h.pos
  apply SignExplicit103.price h.hl (by positivity) (by positivity)
  · field_simp
    linarith only [h.big,h.mg (by decide : 1 ≤ 22)]
  · field_simp
    linarith only [h.big,h.mg (by decide : 1 ≤ 15)]

end
section
variable (g : Board A ℓ d n X)
include g

lemma many : 100*d*n + d/10000*(2*10*n) ≤ (n*√ℓ/d-X)*(d/10000)^2 := by
  have h₁ : 10^12 ≤ √ℓ := by
    rw [le_sqrt (by norm_num) g.pos.le]
    linarith only [g.ample (by decide : 0 < 100)]
  have hd := g.hd
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ g.hn.le,g.few,g.hn]
end
variable {N : ℕ}
theorem check (g : Board A ℓ (exp ℓ) N X) (ht : T ≤ A) (ht' : 0 < T) :
    SignMean103.Check (ℓ/A) ℓ 140000 (ThresholdBD50.radius N ℓ) (ThresholdBD50.limit ℓ)
    (1/A^2) (1/A^3) (A^5*(exp ℓ)^2/(N*ℓ^2)) (A^4) T N X (N/exp ℓ)
    (level ℓ A) (2*N*unitCost (level ℓ A) (1/(ℓ/A))) := by
  have ha := g.apos
  have hl := g.pos
  have hn := g.hn
  unfold SignMean103.Check
  rw [show 1/(ℓ/A) = A/ℓ by field_simp]
  refine ⟨1/A^7,A^30,1/A^6,A^2,1/A^4,A^5*(exp ℓ)^2/(N*ℓ^2),
    by positivity,(div_le_one (by positivity)).mpr (one_le_pow₀ g.major),ten g.toGiant,
    one_le_pow₀ g.major,by positivity,by positivity,by positivity,by positivity,
    g.lowCharge,g.highCharge,le_rfl,g.gap,majorPrice g.toGiant,
    ⟨1/A^7,1/A^7,by positivity,g.tiny,g.smallCut,minorPrice g.toGiant⟩,by positivity,
    4*(exp ℓ)^3/N,N*ℓ/(8*exp ℓ),level ℓ A+1,ℓ/8,A^2,exp ℓ/10000,
    g.ramp g.lo ?_,g.eta,g.beta,by positivity,by positivity,
    g.plentiful ht ht',g.sparse g.hi,SignExplicit103.many g⟩
  linarith only [mul_le_mul_of_nonneg_right g.upper hn.le]
variable {N Q D m J : ℕ} {R K : ℝ}

theorem inputs (g : Board A ℓ (exp ℓ) N X) (ht : T ≤ A) (ht' : 1 ≤ T)
    (hr : 2*R ≤ A) (hmin : 10^36 ≤ ℓ) :
    SignMean103.Scalars R T ℓ 10000 (1/10^10) (1/100) (Allowance50.cutoff N (exp ℓ) ℓ)
    140000 (ThresholdBD50.radius N ℓ) (ThresholdBD50.limit ℓ) N X (N/exp ℓ) (ℓ/A)
    (level ℓ A) (2*N*unitCost (level ℓ A) (1/(ℓ/A))) := by
  have ha := g.apos
  have hl := g.pos
  have hn := g.hn
  have hp := g.ample (by decide : 1 < 100)
  refine ⟨A^2,1/A^2,1/A^3,A^5*(exp ℓ)^2/(N*ℓ^2),A^4,?_,?_,?_,?_,?_,?_,
    by positivity,by positivity,by positivity,by positivity,
    g.pay rfl hmin,g.spare,SignExplicit103.check g ht (by linarith only [ht'])⟩
  · rw [le_div_iff₀ ha];linarith only [hp,ha]
  · rw [div_le_iff₀ ha];linarith only [mul_le_mul_of_nonneg_left g.major hl.le,hl]
  · rw [div_le_iff₀ ha]
    have he := mul_le_mul ht' g.major zero_le_one (by linarith only [ht'] : 0 ≤ T)
    linarith only [mul_le_mul_of_nonneg_left he hl.le]
  · have hle : A ≤ ℓ := by linarith only [hp,g.apos]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ A+ℓ by positivity),
      mul_le_mul_of_nonneg_left hle ha.le]
  · linarith only [g.big,g.mg (by decide : 1 ≤ 2)]
  field_simp
  linarith only [g.big]
end SignExplicit103
#print axioms SignExplicit103.price
#print axioms SignExplicit103.ten
#print axioms SignExplicit103.majorPrice
#print axioms SignExplicit103.minorPrice
#print axioms SignExplicit103.many
#print axioms SignExplicit103.check
#print axioms SignExplicit103.inputs
