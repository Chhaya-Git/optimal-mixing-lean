module
public import Rec45

@[expose] public section

noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Shape45 Geometry45 Cutoff45
namespace High105
set_option maxHeartbeats 1600000

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
    {L : V → Finset C} {ℓ b : ℝ} {x z : V}

/-- Use the larger list scale for the experiment and its terminal test, but
    keep the count threshold and final probability at the degree scale. -/
theorem gamma_tail (hl : 10^36 ≤ ℓ) (hb : ℓ ≤ b) (hd : ((G.nb z).card:ℝ) ≤ exp ℓ)
    (L : V → Finset C) (x : V) (s : LState G L) {h₀ : ℝ}
    (hh : exp ℓ / (10 * ℓ^3) ≤ h₀) :
    (experiment L (U G z z x) (lim b)).hit (Gamma45.event L b x (z,z) h₀) s ≤
      exp (-(exp ℓ / ℓ^10)) := by
  have hc : (I G z z x).card ≤ (G.nb z).card := card_le_card (fun _ hj => I_mem G hj)
  have he : exp (-b / 10^6) ≤ exp (-ℓ / 10^6) := exp_le_exp.mpr (by linarith only [hb])
  have h := Gamma45.binomial L b x (z,z) h₀ s
  rw [Gamma45.sites_eq] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le he _)
    (Nat.cast_nonneg _)).trans ?_)
  exact (Gamma45.choose_le hl ((Nat.cast_le.mpr hc).trans hd)
    (hh.trans (Nat.le_ceil _))).trans (Gamma45.price_le hl)

theorem centre_hit (S : Boundary44.Setup (LState G L) V (V × V))
    (hC : S.C = Cdir G x)
    (hF : S.short = fun s u => Frame45.short L b s u.1)
    (hR : ∀ s u, S.R s 1 u = EndPass L b (Shape45.S G u.1 u.2 x) s u.1)
    (hl : 10^36 ≤ ℓ) (hb : 10000*ℓ ≤ b) (hd : ((G.nb z).card:ℝ) ≤ exp ℓ)
    (a : Option (Fin 0 × V × V)) (s : LState G L) :
    (experiment L (U G z z x) (lim b)).hit (fun t =>
      S.toLevels.centreEv 0 t S.short (⌈(Size45.D ℓ:ℝ)/4⌉₊:ℝ) (z,z) a) s ≤
      exp (-(exp ℓ / ℓ^10)) := by
  rcases a with _ | ⟨k,u⟩
  · refine le_trans (Marked44.hit_mono _ (fun t ht => ?_) s)
      (gamma_tail hl (by linarith only [hl,hb] : ℓ ≤ b) hd L x s (Size45.ceil hl))
    unfold Gamma45.event
    refine le_trans ht (Nat.cast_le.mpr (card_le_card ?_))
    intro w hw
    obtain ⟨hw,hs,hr⟩ := mem_filter.mp hw
    change w ∈ S.C (z,z) at hw
    change S.R t 1 w at hr
    rw [hC] at hw
    rw [hF] at hs
    rw [hR] at hr
    exact mem_filter.mpr ⟨hw,hs,hr⟩
  · exact Fin.elim0 k

end High105

#print axioms High105.gamma_tail
#print axioms High105.centre_hit
