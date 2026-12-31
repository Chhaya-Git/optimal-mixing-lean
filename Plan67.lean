module
public import Mark67

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Vacant67
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Weight60 Trim59 Free45 Stable65
open Local56 Next57 Raise58 Independent44 Lift52 Rates49
open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
variable {C : Type*} [Fintype C] {G : Network V} {U : Finset V}
variable {σ : G.State C} {κ ℓ K J₀ j₀ C₀ b : ℝ} {h : ℕ}
variable (f : Pins50.Space G U σ → ℝ) (u b : ℝ)
variable (i : C) (t : Pins50.Space G U σ)


/-- The two uniform price bounds and the exceptional squared-field charge. -/
def Plan (ℓ C₀ J₀ j₀ a k g R : ℝ) :=
  let L := 1/b
  let N := LocalU50.N (Pins50.free G U)
  let w := Moment50.weights G U (Fintype.card C) ℓ
  let m := data (value f u b i t) b
  let μ := mass b i t
  let E := mean μ (m.E (Star53.act b t))
  let h := mean μ (Diff f u b i t w)
  let h₀ := mean μ (Diff f u b i t (Flat V))
  ∃ (z H p q β η : ℝ) (B : Star53.Space i t → Prop),
    0 < z ∧ z ≤ 1 ∧ 2*L ≤ z^2 ∧ 1 ≤ H ∧ 0 ≤ p ∧ 0 ≤ q ∧
    (0 ≤ E ∧ 0 ≤ h ∧ 0 ≤ h₀) ∧
    z+2304*L^2+4*z+2050*p+β ≤ a ∧
    4*z+6*(z+152*L)+16*(p+q)*L*H ≤ k ∧
    η ≤ g ∧
    2050*q*mean μ (marks b m.F (mask N B)) ≤ β*E + η*h₀ + R ∧
    Price ℓ C₀ (1024*ℓ) (70000*ℓ) 2 L (p+q) ∧
    (Price ℓ C₀ (1024*ℓ) (70000*ℓ) 2 L p ∨
      (∃ v y, 0 < y ∧ j₀*L ≤ y^2 ∧ v+2*y ≤ p ∧
        Price ℓ C₀ (1024*ℓ) (70000*ℓ) 2 (L/H) v) ∧
      ∀ s, ¬ B s → Rich (exp ℓ) J₀ H L s b)

theorem apply_plan [Nonempty V] {a k g R : ℝ}
    (spec : Centred45.residual G (exp ℓ)) (hb : 4 ≤ b)
    (h : Plan f u b i t ℓ C₀ J₀ j₀ a k g R) :
    Join66.Remain f u b i t ℓ C₀ J₀ j₀ a k g R := by
  obtain ⟨z,H,p,q,β,η,B,hz,hz',hl,hH,hp,hq,nn,h₁,h₂,h₃,hu,coarse,fine⟩ := h
  let d := fun s => p+q*hit B s
  have posb : 0 < b := by linarith
  have hs (s : Star53.Space i t) : 0 ≤ hit B s := by unfold hit; split <;> norm_num
  refine ⟨z,d,hz,hz',hl,fun s => add_nonneg hp (mul_nonneg hq (hs s)),
    ⟨H,p,q,hit B,_,4*z,β,η,⟨by positivity,by linarith,hp,hq⟩,nn,hs,fun _ => le_rfl,
      hu,h₁,h₂,h₃⟩,le_rfl,hH,?_,mask _ B,sees _ B,cover _ B,le_rfl⟩
  intro s
  by_cases he : B s
  · have v : d s = p+q := by simp [d,hit,he]
    rw [v]; exact Or.inl coarse
  have v : d s = p := by simp [d,hit,he]
  rw [v]; rcases fine with h|⟨hv,r⟩
  · exact Or.inl h
  have hl' : 1/b < 1 := (one_div_le_one_div_of_le (by norm_num) hb).trans_lt (by norm_num)
  refine Or.inr ⟨hv,?_⟩
  exact many spec (exp_pos _) (by positivity) hl' posb
    (fun x => one_div_le_one_div_of_le posb (le_max_left _ _)) (r s he)
#print axioms apply_plan

end Vacant67
