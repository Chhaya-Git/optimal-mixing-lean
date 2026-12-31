module
public import Test66

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Join66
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
    0 < z ∧ z ≤ 1 ∧ 2*L ≤ z^2 ∧ (∀ j, 0 ≤ d j) ∧
    ∃ q : Trim59.Ledger d L z (mean μ (m.E l))
      (mean μ (Diff f u b i t w)) (mean μ (Diff f u b i t (Flat V)))
      a k g R,
      4*z ≤ q.α ∧ 1 ≤ q.H ∧
      (∀ s, Stable65.Estimate ℓ C₀ (1024*ℓ) (70000*ℓ) J₀ j₀ (exp ℓ) L q.H (d s) s b) ∧
      ∃ e' : V → Star53.Space i t → ℝ,
        (∀ x, Mark N x (e' x)) ∧ (∀ x j, q.j j ≤ e' x j) ∧
        mean μ (marks b m.F e') ≤ q.U

def Spatial (G : Network V) (ℓ C₀ J₀ j₀ : ℝ) :=
  0 < j₀ ∧ Stable65.few G J₀ j₀ ∧ 0 ≤ C₀ ∧
    Cut62.JS G ℓ C₀ (exp ℓ / Fintype.card V)

theorem site [Nonempty V] {a k g R : ℝ}
    (H : Frame45.Frame G (fun _ => (univ : Finset C)) ℓ K)
    (hc : sparseClosed G.nb h Uᶜ) (hh : (h:ℝ) ≤ ℓ^2)
    (y : CutsC50.Lower G ℓ 1024) (v : UpperX50.Upper G ℓ 1024)
    (sp : Spatial G ℓ C₀ J₀ j₀) (spec : Centred45.residual G (exp ℓ)) (hb : 4 ≤ b)
    (q : Remain f u b i t ℓ C₀ J₀ j₀ a k g R) :
    Pale61.LocalData f u b i t (Moment50.weights G U (Fintype.card C) ℓ) a k g R := by
  have hb' : 0 < b := by linarith
  have hL : 1 / b ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hb
  have actL (x : V) : Star53.act b t x ≤ 1/b :=
    one_div_le_one_div_of_le hb' (le_max_left _ _)
  obtain ⟨hN,hs,hw,hD,he⟩ := LocalU50.free H hc hh σ (fun x => (actL x).trans hL)
  obtain ⟨z,d,hz,hz',hl,hd,q,hα,hH,hp,hm⟩ := q
  obtain ⟨hj,ha,hC,hJ⟩ := sp
  have ed := regular y v hJ hC (by linarith [H.min])
  refine ⟨_,1/b,z,d,by positivity,hL,hz,hz',by linarith [sq_nonneg z],hN,hs,hw,actL,hd,q,
    _,2,z,hD,by norm_num,hz,hα,fun x => by linarith [actL x],he,hH,?_,hm⟩
  exact fun j => spectrum hD spec hN hb' j ed (by positivity) (by linarith) hj ha (hp j)
#print axioms site

end Join66
