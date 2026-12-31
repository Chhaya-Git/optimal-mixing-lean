module
public import Pins98

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Redraw93 Real CutsC50
set_option maxHeartbeats 1300000
variable {V C : Type*} {G : Network V} {A : V → Finset C} {s : V → C}
    {blank b : C} {S D : Finset V} {d k : ℕ} {ℓ c : ℝ}

open Rare44 Penalty87 PlanE50
variable [Fintype V] {C₀ c₀ : ℝ}

/-- In the portion of Section 9 with many sites remaining, one may
place the next colour exactly on its target class. Taking T empty gives
clearing alone. The exterior includes the fixed prescriptions Z. -/
def stage98 (d : ℕ) (C₀ : ℝ) (G : Network V) : Prop :=
  let ℓ := log (d:ℝ)
  ∀ q, Penalty87.eligible d ℓ q →
    ∀ j : ℕ, j < deletionLimit q →
    ∀ (s : V → Option (Fin (q-j))) (Z : Finset V) (A : V → Finset (Option (Fin (q-j)))),
      Admissible G none A s →
      (Z.card:ℝ) ≤ Fintype.card V/((d:ℝ)*ℓ^10) →
      (∀ x ∉ Z, A x = univ) → (∀ x ∈ Z, A x = {s x}) →
      let t := 1-fractionOf (exterior s none)
      1-C₀/ℓ ≤ t → t ≤ 1-(j:ℝ)/deletionLimit q →
      let S := active s none \ Z
      (∀ x ∈ S, (((G.nb x ∩ Z).image s).card:ℝ) ≤ ℓ) →
      ∀ (i : Fin (q-j)) (T : Finset V), T ⊆ S →
        (∀ x ∈ T, ∀ y ∈ G.nb x, y ∉ T) →
        (∀ x ∈ T, ∀ y ∈ G.nb x, y ∉ S → s y ≠ some i) →
        ∃ v, Reach G none A s v ∧ (∀ x ∈ T, v x = some i) ∧
          (∀ x ∈ S \ T, v x ≠ some i) ∧ (∀ x ∉ S, v x = s x)

theorem stage98_of [Nonempty V] (hr : ∀ x, (G.nb x).card = d) (hd : 1 < d)
    (hl : 10^36 ≤ log (d:ℝ)) (hC : 4*C₀ ≤ log (log d)) (hC₀ : 0 ≤ C₀)
    (hpos : 0 < c) (hlo : c ≤ 1) (hhi : c ≤ c₀) (hbig : 4096 ≤ c*log d)
    (hg : ready97 d C₀ c₀ G) (hthin : thin98 d (log d) (c/64) G) :
    stage98 d C₀ G := by
  intro q hq j hj s Z A hs hz ha hfix t ht ht' S hban i T hT hind hfree
  have hp := eligible97 hd hl hC hC₀ hq hj ht ht'
  obtain ⟨z,hz',hsmall,hb⟩ := hg.1 q hq j hj s Z A hs hz ha ht ht' (some i)
  have hpin := pins98 hz' hs hfix
  have he : active z none \ Z = S := by rw [hz'.active_eq]
  have hout : ∀ x ∈ active z none \ Z,
      (((G.nb x \ (active z none \ Z)).image z).card:ℝ) ≤ 1+log d := by
    rw [he]
    exact fun x hx => outside98 hpin (hban x hx)
  have hlog := (exp_log (show 0 < (d:ℝ) by exact_mod_cast (show 0 < d by omega))).symm
  have hm := mul_le_mul_of_nonneg_right hhi (show 0 ≤ log (d:ℝ) by linarith only [hl])
  obtain ⟨v,hv,hclear,hoff⟩ := apply98 hr hg.2.2.2 hlog hl hthin hbig hpos hlo hm
    hp.1 hp.2.2.1 z A Z (some i) (hz'.valid hs) ha hsmall hb hout
  rw [he] at hclear hoff
  refine clear_then_place98 hs (Option.some_ne_none i) hT
    (fun _ hx => mem_active.mp (mem_sdiff.mp hx).1) hind hfree ?_
    ⟨v,hz'.trans hv,hclear,fun x hx => (hoff x hx).trans (hpin x hx)⟩
  intro x hx
  rw [ha x (mem_sdiff.mp (hT hx)).2]
  exact mem_univ _

end PaperB.Clear97
#print axioms PaperB.Clear97.stage98_of
