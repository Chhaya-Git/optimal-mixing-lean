module
public import SignExplicit103
public import SignPlan103

@[expose] public section
/-! The original missing-colour test suffices for the cost-ten
comparison. The local ledger and the signed conclusion are unchanged.
Adapted from Mean69, with the intermediate probe passed directly to
the signed test. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace SignMean103
open Mean69
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52 Local56
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}
open Vacant67 Rows55
open Next57 (fill base)
variable {U : Finset V}
open Next57
variable {D : Finset V} {w : V} {F : Space i t → V → ℝ}
    {R δ W : ℝ}
open Raise58
variable {N : Network V} {B : Space i t → Prop} {φ : Space i t → ℝ} {A : V → Finset V}
open Smooth68
variable {d u H J₀ : ℝ}

open Free45
variable {X : Finset V} {t' : LState (cut G X) S} {s' : Space i t'} {ℓ T p r₀ u' : ℝ}

theorem enough_for_rich [Nonempty V] (hd : 0 < d)
    (h : Background54.enough b T ℓ t' i)
    (hn : (X.card:ℝ)+(tr G).card+s'.val.card ≤ Fintype.card V/1024)
    (hs : ¬ excessLevel d b u s') (he : 0 < u') (ht : 0 < r₀) (hp : 0 ≤ 1/(T*ℓ))
    (hH : H ≤ r₀ *((1/(T*ℓ))/(1+1/(T*ℓ))*exp (-((u+2+u')/(1-L)))))
    (h₁ : 3*r₀ ≤ d/(Fintype.card V:ℝ)*
      ((Fintype.card V:ℝ)/1024-100*L*(u+2)*Fintype.card V/u'^2))
    (h₂ : 100*d*Fintype.card V + r₀*(2*10*Fintype.card V) ≤ (J₀-X.card)*r₀^2) :
    SignVacant103.Rich d J₀ H L s' b := by
  obtain ⟨Y,hY,hy,hj⟩ := hosts h hn
  exact ⟨Y,u+2,u',r₀,1/(T*ℓ),hY,ht,he,hp,le_of_not_gt hs,hH,
    h₁.trans (mul_le_mul_of_nonneg_left (sub_le_sub hy le_rfl) (by positivity)),
    le_trans (add_le_add (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_univ Y)) (by positivity)) le_rfl) h₂,hj⟩
end SignMean103
end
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
    SignSmooth103.Probe b ℓ C₀ J₀ j₀ a k g A₀ T G U σ i t := by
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
  exact SignMean103.enough_for_rich (exp_pos _) he ha' hj hw hr (by positivity) h₉ h₁₀
    (h₁₁.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hx _) (sq_nonneg _)))

variable {R c α δ : ℝ}

theorem stars [Nonempty V] {f : G.State C → ℝ}
    (H : GeometryG50.bounded G 5) (hs : GeometryG50.simple G)
    (hl : 1 ≤ ℓ) (hw : ∀ x y, 0 ≤ Moment50.weights G U (Fintype.card C) ℓ x y)
    (lower : CutsC50.Lower G ℓ 1024) (upper : UpperX50.Upper G ℓ 1024)
    (sp : Join66.Spatial G ℓ C₀ J₀ j₀) (spec : Centred45.residual G (exp ℓ))
    (h : Miss G (exp ℓ) (1/b) v ε)
    (hd : 10^12 ≤ exp ℓ)
    (hdeg : ∀ x, ((G.nb x).card:ℝ) ≤ exp ℓ)
    (hx : (Uᶜ.card:ℝ) ≤ X₀) (hX : X₀ ≤ Fintype.card V /4096)
    (ht : Rare44.mass (RegularB50.triangle G) ≤ h₀) (hh : h₀ ≤ Fintype.card V/4096)
    (hc : SignMean103.Scalars R T ℓ κ c α δ C₀ J₀ j₀ (Fintype.card V) X₀ h₀ b v ε) :
    Signs61.Stars G U R T ℓ κ c α δ σ f := by
  refine SignJoin103.stars H hs hl hw lower upper sp spec ?_
  intro _ _
  obtain ⟨W,a,k,z,A₀,hb,h₁,h₂,h₃,h₄,h₅,ha,hk,hz,hA,h₆,h₇,hp⟩ := hc
  refine ⟨b,W,a,k,z,A₀,hb,h₁,h₂,h₃,h₄,h₅,ha,hk,hz,hA,h₆,h₇,?_⟩
  intro i t
  refine SignVacant103.apply_plan _ _ _ i t spec hb ?_
  exact SignSmooth103.pass _ _ _ i t hb hw
    (SignMean103.certify h spec hd hb hdeg hx hX ht hh hp i t)

end SignMean103
end
#print axioms SignMean103.enough_for_rich
#print axioms SignMean103.certify
#print axioms SignMean103.stars
