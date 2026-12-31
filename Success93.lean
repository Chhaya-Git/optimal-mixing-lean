module
public import Redraw93
public import Avoid93
public import Hit93
public import Tail93

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93
open Finset Real Penalty87

variable {V C : Type*} [Fintype C] [DecidableEq C] {G : Network V}
  {c : V → C} {F R : Finset V} {x : V} {i : C} {ℓ K : ℝ}

/-- Tested colours whose only user in the neighbourhood is a retained
flexible site. Every such colour is safe at all unchanged neighbours. -/
def Lists.usable (D : Lists c F) (G : Network V) (blank : C)
    (R : Finset V) (x : V) (ℓ K : ℝ) :=
  (required c blank x).filter fun i =>
    neighbourCount G c x i = 1 ∧ (∃ y ∈ R, c y = i ∧ y ∈ F) ∧ D.load G x i ≤ K*ℓ

omit [Fintype C] in
theorem sole_user (h : neighbourCount G c x i = 1)
    {y : V} (hy : y ∈ G.nb x) (he : c y = i) :
    ∀ z ∈ G.nb x, c z = i → z = y := by
  obtain ⟨v,hv⟩ := card_eq_one.mp h
  have hs (z : V) (hz : z ∈ G.nb x) (hi : c z = i) : z = v := by
    have : z ∈ (G.nb x).filter (fun u => c u = i) := mem_filter.mpr ⟨hz,hi⟩
    rwa [hv,mem_singleton] at this
  exact fun z hz hi => (hs z hz hi).trans (hs y hy he).symm

theorem Lists.release_probability (D : Lists c F) (hl : 2 ≤ ℓ)
    (hr : R ⊆ G.nb x) (hn : neighbourCount G c x i = 1)
    (hy : ∃ y ∈ R, c y = i ∧ y ∈ F) (ht : D.load G x i ≤ K*ℓ) :
    (exp (-2*K)/2)/ℓ ≤ Coupon.miss (R.toList.map (D.draw hl)) i := by
  obtain ⟨y,hy,he,hf⟩ := hy
  have hp : 0 < ℓ := by linarith
  have hb : 1/2/ℓ ≤ 1 - (D.draw hl y).p i := by
    simp only [draw,he,hf,↓reduceIte]
    linarith only [div_le_div_of_nonneg_right (D.weight_le y i) hp.le,
      show 1/ℓ = 2*(1/2/ℓ) by ring]
  have ho (z : V) (hz : z ∈ R.erase y) :
      (D.draw hl z).p i = D.weight z i / ℓ := by
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    have hne' : i ≠ c z := fun h => hne (sole_user hn (hr hy) he z (hr hz) h.symm)
    simp [draw,hne']
  have hs (z : V) (hz : z ∈ R.erase y) : (D.draw hl z).p i ≤ 1/2 := by
    rw [ho z hz,div_le_iff₀ hp]
    linarith only [D.weight_le z i,hl]
  have hm : ∑ z ∈ R.erase y, (D.draw hl z).p i ≤ K := by
    rw [sum_congr rfl ho,← sum_div,div_le_iff₀ hp]
    exact (sum_le_sum_of_subset_of_nonneg ((erase_subset y R).trans hr)
      (fun z _ _ => D.weight_nonneg z i)).trans ht
  rw [miss_prod,← mul_prod_erase _ _ hy]
  refine le_trans ?_ (mul_le_mul hb (avoid_other _ _ _ hs hm) (exp_pos _).le
    ((by positivity : 0 ≤ 1/2/ℓ).trans hb))
  exact le_of_eq (by ring)

end PaperB.Redraw93
#print axioms PaperB.Redraw93.Lists.release_probability
