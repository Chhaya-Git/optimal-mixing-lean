module
public import Interface106

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Graph49 Forms50
open PaperB.Fibres High105 Spectral45 Flags.Secant.Adaptive Pins50 Transport50
open Moment50
namespace HighMoment106
set_option maxHeartbeats 1700000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {ℓ K κ c α δ : ℝ} {m h : ℕ}



def Sign (G : Network V) (U : Finset V) (ℓ κ c α δ : ℝ)
    (i : G.State C) (f : G.State C → ℝ) :=
  let g := pull U i f
  let n := (Fintype.card (Space G U i):ℝ)
  energy (κ*ℓ) g = 2*n → second (κ*ℓ) g ≤ n*δ →
    signedBound (κ*ℓ) c α g (weights G U (Fintype.card C) ℓ)

lemma frame {U : Finset V} {h : ℕ} (H : Frame A (fun _ => (univ : Finset C)) ℓ K)
    (hc : sparseClosed A.nb h Uᶜ) (hh : (h:ℝ) ≤ ℓ^2) (i : A.State C) :
    Frame (free A U) (lists A U i) ℓ K :=
  subgraph H (Pins50.sub A U) (fun x =>
    le_trans (le_add_of_nonneg_right zero_le_one) (Pins50.bans A U i hc hh (by linarith [H.min]) x))

variable (lists_ok : ListEstimate V C)
include lists_ok
variable (H : Frame A (fun _ => (univ : Finset C)) ℓ (κ*ℓ))
    (htop : (Fintype.card C:ℝ) ≤ 2*exp ℓ)
    (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hb : bilinear A (exp ℓ)) (he : expansion A (exp ℓ))
    (hh : (h:ℝ) ≤ ℓ^2) (hm : 4 * exp ℓ ^ 2 ≤ m)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (hc : 0 < c)
    (ha : α ≤ 1/64) (hsmall : 800 * c ≤ α)
    (U : Finset V) (hU : sparseClosed A.nb h Uᶜ)
    (hd : δ/2 ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hwt : ∀ i : A.State C, PaperB.Redraw93.weighted106 (free A U) (lists A U i) ℓ (κ*ℓ))
include H htop hn hb he hh hm hκ hk hc ha hsmall hU hd hwt

theorem local_test (i : A.State C) (f : A.State C → ℝ) (p : Sign A U ℓ κ c α δ i f)
    (h1 : fibreMean (A.pin U) A.uniform (A.pin U i)
      (Flags.Secant.Adaptive.Fibre.energyAt A.uniform (A.siteLaw C (κ*ℓ)) U f) = 1)
    (h2 : fibreMean (A.pin U) A.uniform (A.pin U i)
      (Flags.Secant.Adaptive.Fibre.squareAt A.uniform (A.siteLaw C (κ*ℓ)) U f) ≤ δ) :
    c ≤ fibreMean (A.pin U) A.uniform (A.pin U i)
      (Flags.Secant.Adaptive.Fibre.weightAt A.uniform (A.siteLaw C (κ*ℓ)) U
        (weights A U (Fintype.card C) ℓ) f) := by
  let n := (Fintype.card (Space A U i):ℝ)
  let g := pull U i f
  let w := weights A U (Fintype.card C) ℓ
  have hn' : 0 < n := by
    have e : Nonempty (Space A U i) :=
      ⟨Pins50.lift A U i ⟨i,rfl⟩ (fun v => i.val v)⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have e : energy (κ*ℓ) g = 2*n := by rw [energy_eq,h1,mul_one]
  have d : second (κ*ℓ) g ≤ n*δ := by
    rw [square_eq]; exact mul_le_mul_of_nonneg_left h2 hn'.le
  have inp := p e d
  have H' := frame H hU hh i
  have b' := bilinear_mono (Pins50.sub A U) hb
  have e' := expansion_mono (Pins50.sub A U) he
  have ban := Pins50.bans A U i hU hh (by linarith [H.min])
  have hlist := (lists_ok H' htop hn b' e' ban (Pins50.sub A U) (by linarith only [hκ])
    (hk.trans (le_self_pow₀ (by linarith only [H.min]) (by decide))) H.deg hm).2 g
  have hw : ∀ x y, 0 ≤ w x y := HighWeights106.nonneg H' A
  have h₂ : second (κ*ℓ) g ≤ δ/2 * energy (κ*ℓ) g := by
    rw [e]; linarith only [d]
  have hem := hwt i κ hκ hk g _ hd h₂
  have hs := HighBound106.smaller H' htop hκ (HighWeights106.actual H' (Pins50.sub A U)) g ha
  have h := finish (le_refl (1:ℝ)) hc (by linarith only [ha] : α ≤ 1/2)
    (by simpa using hsmall : 800*1*c ≤ α) (diag_nn (κ*ℓ) g) (deriv_nn (κ*ℓ) g w hw)
    (by rw [mul_one,mul_one]; exact hlist)
    (hem.trans (mul_le_mul_of_nonneg_right (by norm_num) (energy_nn _ _))) hs inp
  change c/2 * energy (κ*ℓ) g ≤ weighted (κ*ℓ) (pull U i f) w at h
  rw [e, weighted_eq] at h
  apply le_of_mul_le_mul_left _ hn'
  exact (show n*c = c/2*(2*n) by ring).trans_le h

variable [Nonempty (A.State C)]

theorem test (p : ∀ (i : A.State C) f, Sign A U ℓ κ c α δ i f) :
    let w := weights A U (Fintype.card C) ℓ
    feasible A.near U m w ∧
      Flags.Secant.Adaptive.Fibre.lowTest A.uniform (A.siteLaw C (κ*ℓ)) U (A.pin U) w c δ := by
  obtain ⟨j⟩ := ‹Nonempty (A.State C)›
  have H' := frame H hU hh j
  have ban := Pins50.bans A U j hU hh (by linarith [H.min])
  have E := lists_ok H' htop hn (bilinear_mono (Pins50.sub A U) hb)
    (expansion_mono (Pins50.sub A U) he) ban (Pins50.sub A U) (by linarith only [hκ])
    (hk.trans (le_self_pow₀ (by linarith only [H.min]) (by decide))) H.deg hm
  refine ⟨E.1 U,?_⟩
  intro a hpos f h1 h2
  obtain ⟨i,hi⟩ : ∃ i : A.State C, A.pin U i = a := by
    by_contra! h
    simp [fibreMass,h] at hpos
  subst a
  exact HighMoment106.local_test lists_ok H htop hn hb he hh hm hκ hk hc ha hsmall U hU hd hwt i f (p i f) h1 h2

end HighMoment106
#print axioms HighMoment106.local_test
#print axioms HighMoment106.test

