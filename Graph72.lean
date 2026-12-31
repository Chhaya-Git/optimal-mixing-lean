module
public import Inputs72
public import Coefficient72

@[expose] public section

/-! The off-band estimate with a polynomial coefficient and one spectral event. -/
noncomputable section
open scoped Classical
open Finset Real Flags Flags.Secant Flags.Secant.Adaptive PaperB.Fibres
open PresetF50 RegimeF50 GeometryG50 SizeG50
namespace PaperB.Network
set_option maxHeartbeats 2400000
variable {V C : Type*} [Fintype V] [Fintype C] [Nonempty V] [Nonempty C]
variable {ℓ K : ℝ} {m J d : ℕ}
open Explicit72
def startSize (K : ℝ) := 10^24+2*R+T K

structure Window (N d q : ℕ) (ℓ K : ℝ) : Prop where
  min : 10^36 ≤ ℓ
  log : exp ℓ = (d:ℝ)
  size : (d:ℝ)^6 ≤ N
  colors : 0 < q
  off : (d:ℝ)/q ≤ RangeF50.limit ℓ
  lower : ℓ/2 ≤ (d:ℝ)/q
  pos : 1 ≤ K
  rare : q*exp (-(d:ℝ)/q) ≤ K*ℓ
  start : (startSize K)^100 ≤ Real.log ℓ

namespace Window
variable {N q : ℕ} (h : Window N d q ℓ K)
include h

lemma base : 1 ≤ T K := by
  unfold PresetF50.T ChooseH50.cap
  have h₀ := ChooseH50.high (R:=R) h.pos
  have ht : 1 ≤ Real.exp (6*ChooseH50.gap K R+3) :=
    Real.one_le_exp (by linarith only [h₀,hr'])
  exact one_le_mul_of_one_le_of_one_le (by linarith only [h.pos]) ht

lemma giant : Giant (startSize K) ℓ :=
  ⟨by unfold startSize;linarith only [hr',h.base],h.start,h.start.trans (by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < ℓ by linarith only [h.min])])⟩

lemma data : ScopeH50.Data N d ℓ := by
  have hd : 1 ≤ (d:ℝ) := by linarith only [h.min,h.log,Real.add_one_le_exp ℓ]
  exact ⟨h.min,h.log,(pow_le_pow_right₀ hd (by decide : 2 ≤ 6)).trans h.size⟩

lemma regime : Regime N d q (4*d^2) (steps N d ℓ) ℓ K :=
  ⟨h.min,h.log,h.size,h.colors,h.off,h.lower,h.pos,h.rare,by
    have ht : T K ≤ startSize K := by unfold startSize; linarith only [hr']
    exact ht.trans ((le_self_pow₀ h.giant.major (by decide : 100 ≠ 0)).trans h.giant.power),
      budget h.data⟩
end Window

def explicit_mixing (G : Network V) (C : Type*) [Fintype C] [Nonempty C]
    (d : ℕ) (ℓ : ℝ) :=
  Centred45.residual G (exp ℓ) → Nonempty (G.State C) ∧
  (∃ L : ℝ, 0 < L ∧ L ≤ 10^12*(d:ℝ)^3*ℓ^14 ∧
    let B := Fintype.card V * log (Fintype.card C)
    (∀ f, entropy G.uniform f ≤ L * Chain.localVariance G.uniform (G.siteLaw C (10000*ℓ)) f) ∧
    (∀ g, (∀ i, 0 ≤ g i) → ent G.uniform g ≤ L *
      ∑ x, tot G.uniform ((G.siteLaw C (10000*ℓ) x).conditionalEnt G.uniform g)) ∧
    (∀ g : G.State C → ℝ, (∀ i, 0 ≤ g i) → ∀ t : ℕ, ent G.uniform (G.heat^[t] g) ≤
       exp (-(t:ℝ)/(L*Fintype.card V)) * ent G.uniform g) ∧
    (∀ η : ℝ, 0 < η → ∀ k t : ℕ, L*Fintype.card V*log (B / log (1+η)) ≤ (k:ℝ) →
       k+k ≤ t → ∀ x y : G.State C,
       |G.heat^[t] (fun i => @ite ℝ (y = i) (Classical.propDecidable _) 1 0) x / G.uniform y - 1| ≤ η))

theorem off_band_explicit
    (H : Window (Fintype.card V) d (Fintype.card C) ℓ K)
    (hm : Even (Fintype.card V*d)) :
    EnsembleY50.uniform d (fun G : Network V =>
      ¬G.explicit_mixing C d ℓ) ≤ scale_error (Fintype.card V) d ℓ := by
  have g := H.giant
  have hr := H.regime
  have hs := off_band_scale hr hm (Explicit72.shape hr g)
  refine le_trans (LawM50.mono d ?_) hs
  intro G _ hn ht
  apply hn
  intro hres
  obtain ⟨hcol,hc⟩ := ht hres
  have ha := Explicit72.inputs (actual hr g)
    (by unfold startSize;linarith only [hr'] : T K ≤ startSize K) H.base
    (by unfold startSize;linarith only [H.base] : 2*R ≤ startSize K) H.min
  have hl := H.data.hℓ
  have hv := H.data.hn
  have hd := H.data.hd
  have hj : 0 < steps (Fintype.card V) d ℓ := by unfold steps; omega
  have hb : 4*exp ℓ^2 ≤ (↑(4*d^2:ℕ):ℝ) := by rw [H.log];push_cast;rfl
  have he := hc hj (by norm_num) (by unfold Allowance50.cutoff; positivity)
    (le_refl _) (by linarith only [H.min]) (by norm_num) (by norm_num) hb (le_refl _) ha
  refine ⟨hcol,_,?_,Explicit72.coef_bound hr,?_⟩
  · have hlog : 0 ≤ Real.log (Fintype.card C) := Real.log_nonneg
      (by exact_mod_cast (show 1 ≤ Fintype.card C from H.colors))
    unfold coef Allowance50.cutoff
    positivity
  unfold coef
  rw [←H.log]
  exact he
#print axioms off_band_explicit
end PaperB.Network

