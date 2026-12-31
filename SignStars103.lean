module
public import SignGeometry103

@[expose] public section
/-! Signed comparison for the free graph under arbitrary pins. Only
the nonnegative weights refer to the palette. Adapted from Join66. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace SignJoin103
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Weight60 Trim59 Free45 Stable65
open Local56 Next57 Raise58 Independent44 Lift52 Rates49
open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
variable {C : Type*} [Fintype C] {G : Network V} {U : Finset V}
variable {σ : G.State C} {κ ℓ K J₀ j₀ C₀ b : ℝ} {h : ℕ}
variable (f : Pins50.Space G U σ → ℝ) (u b : ℝ)
variable (i : C) (t : Pins50.Space G U σ)

def Remain (ℓ C₀ J₀ j₀ a k g R : ℝ) :=
  ∃ (z : ℝ) (d : Star53.Space i t → ℝ),
    let L := 1/b
    let N := LocalU50.N (Pins50.free G U)
    let w := Moment50.weights G U (Fintype.card C) ℓ
    let m := data (value f u b i t) b
    let μ := mass b i t
    let l := Star53.act b t
    0 < z ∧ z ≤ 1 ∧ 10*L ≤ z^2 ∧ (∀ j, 0 ≤ d j) ∧
    ∃ q : Trim59.Ledger d L z (mean μ (m.E l))
      (mean μ (Diff f u b i t w)) (mean μ (Diff f u b i t (Flat V)))
      a k g R,
      4*z ≤ q.α ∧ 1 ≤ q.H ∧
      (∀ s, SignStable103.Estimate ℓ C₀ (1024*ℓ) (70000*ℓ) J₀ j₀ (exp ℓ) L q.H (d s) s b) ∧
      ∃ e' : V → Star53.Space i t → ℝ,
        (∀ x, Mark N x (e' x)) ∧ (∀ x j, q.j j ≤ e' x j) ∧
        mean μ (marks b m.F e') ≤ q.U

theorem site [Nonempty V] {a k g R : ℝ}
    (H : GeometryG50.bounded G 5) (hs₀ : GeometryG50.simple G)
    (hl₀ : 1 ≤ ℓ) (hw₀ : ∀ x y, 0 ≤ Moment50.weights G U (Fintype.card C) ℓ x y)
    (y : CutsC50.Lower G ℓ 1024) (v : UpperX50.Upper G ℓ 1024)
    (sp : Join66.Spatial G ℓ C₀ J₀ j₀) (spec : Centred45.residual G (exp ℓ)) (hb : 4 ≤ b)
    (q : Remain f u b i t ℓ C₀ J₀ j₀ a k g R) :
    Pale61.LocalData f u b i t (Moment50.weights G U (Fintype.card C) ℓ) a k g R := by
  have hb' : 0 < b := by linarith
  have hL : 1 / b ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hb
  have actL (x : V) : Star53.act b t x ≤ 1/b :=
    one_div_le_one_div_of_le hb' (le_max_left _ _)
  obtain ⟨hN,hs,hw,hD,he⟩ := SignGeo103.free H hs₀ hw₀ (fun x => (actL x).trans hL)
  obtain ⟨z,d,hz,hz',hl,hd,q,hα,hH,hp,hm⟩ := q
  obtain ⟨hj,ha,hC,hJ⟩ := sp
  have ed := SignJoin103.regular y v hJ hC hl₀
  refine ⟨_,1/b,z,d,by positivity,hL,hz,hz',by linarith [sq_nonneg z],hN,hs,hw,actL,hd,q,
    _,10,z,hD,by norm_num,hz,hα,fun x => by linarith [actL x],he,hH,?_,hm⟩
  exact fun j => SignStable103.spectrum hD spec hN hb' j ed (by positivity) (by linarith) hj ha (hp j)
end SignJoin103
end
noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace SignJoin103
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}


open Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open Transport50 Background54
variable {C : Type*} [Fintype C] {G : Network V} {U : Finset V}
variable {σ : G.State C} {κ ℓ K J₀ j₀ C₀ R T c α δ : ℝ} {h : ℕ}

def Inputs (G : Network V) (U : Finset V) (R T ℓ κ c α δ C₀ J₀ j₀ : ℝ)
    (σ : G.State C) (f : G.State C → ℝ) :=
  let g := pull U σ f
  let n := (Fintype.card (Pins50.Space G U σ):ℝ)
  let u := κ*ℓ
  let p := Lift52.price ℓ κ
  Rates49.energy u g = 2*n → Forms50.second u g ≤ n*δ →
    ∃ b W a k z A₀ : ℝ,
      4 ≤ b ∧ b ≤ u ∧ b ≤ T*ℓ ∧ R*(1+b) ≤ ℓ ∧ 2 ≤ W ∧ u ≤ W*b ∧
      0 ≤ a ∧ 0 ≤ k ∧ 0 ≤ z ∧ 0 ≤ A₀ ∧
      a + A₀*(8/ℓ) + z*W*64*(δ/2+p) ≤ c/2 ∧ k*W ≤ α/2 ∧
      ∀ i t, Remain g u b i t ℓ C₀ J₀ j₀ a k z (A₀*charge g u b T ℓ i t)


theorem stars [Nonempty V] {f : G.State C → ℝ}
    (H : GeometryG50.bounded G 5) (hs₀ : GeometryG50.simple G)
    (hl₀ : 1 ≤ ℓ) (hw₀ : ∀ x y, 0 ≤ Moment50.weights G U (Fintype.card C) ℓ x y)
    (y : CutsC50.Lower G ℓ 1024) (v : UpperX50.Upper G ℓ 1024)
    (sp : Join66.Spatial G ℓ C₀ J₀ j₀) (spec : Centred45.residual G (exp ℓ))
    (inp : Inputs G U R T ℓ κ c α δ C₀ J₀ j₀ σ f) :
    Signs61.Stars G U R T ℓ κ c α δ σ f := by
  intro e d
  obtain ⟨b,W,a,k,z,A₀,hb,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := inp e d
  refine ⟨b,W,a,k,z,A₀,by linarith,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,?_⟩
  exact fun i t => site _ _ _ i t H hs₀ hl₀ hw₀ y v sp spec hb (h₁₂ i t)
end SignJoin103
#print axioms SignJoin103.site
#print axioms SignJoin103.stars
