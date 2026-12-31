module
public import Pins50

@[expose] public section

/-! Identify the list generator and pair form with the conditional
operators from the entropy argument, including their normalisations. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Moves49 Rates49 Graph49
open PaperB.Fibres Frame45 Spectral45 Flags.Secant.Adaptive Pins50
namespace Transport50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {U : Finset V}
    {i : G.State C} {x : V}

lemma assigned {H : Network V} {L : V → Finset C} (x : V) (s : LState H L)
    (g : C → ℝ) :
    ∑ t ∈ choices x s, g (t.1.val x) = ∑ c ∈ act L s x, g c := by
  have h : (choices x s).image (fun t => t.1.val x) = act L s x := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hc
      rw [← same ((mem_choices _ _ _).mp ht) (H.loopless x)]
      exact mem_act_self _ _ _
    · rw [card_image_of_injOn, Moves49.card]
      exact fun t ht u hu e => same_colour ((mem_choices _ _ _).mp ht)
        ((mem_choices _ _ _).mp hu) e
  rw [← h, sum_image]
  exact fun t ht u hu e => same_colour ((mem_choices _ _ _).mp ht)
    ((mem_choices _ _ _).mp hu) e

lemma redraw (f : G.State C → ℝ) (s : Space G U i) (hx : x ∈ U) :
    ∑ t ∈ choices x s, f (restore G U i t) =
      ∑ c ∈ G.legal x (restore G U i s), f (G.paint x (restore G U i s) c) := by
  rw [← Pins50.allowed _ _ _ _ _ hx,
    ← assigned x s (fun c => f (G.paint x (restore G U i s) c))]
  refine sum_congr rfl fun t ht => congrArg f (Subtype.ext (funext fun y => ?_))
  have he := (mem_choices _ _ _).mp ht
  by_cases hy : y = x
  · subst y
    have ha : t.1.val x ∈ G.legal x (restore G U i s) := by
      rw [← Pins50.allowed _ _ _ _ _ hx, ← same he ((free G U).loopless x)]
      exact mem_act_self _ _ _
    rw [G.paint_at ha]
    exact ite_eq_left hx
  rw [G.paint_off _ _ hy]
  simp only [restore, he y hy]

def pull (U : Finset V) (i : G.State C) (f : G.State C → ℝ) : Space G U i → ℝ :=
  fun s => f (restore G U i s)

lemma value (u : ℝ) (f : G.State C → ℝ) (s : Space G U i) (hx : x ∈ U) :
    Forms50.site u (pull U i f) x s =
      (G.siteLaw C u x).site G.uniform f (restore G U i s) := by
  rw [Forms50.site, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,
    Moves49.card, rate, Pins50.allowed _ _ _ _ _ hx,
    Flags.Secant.Update.site_apply _ _ G.uniform_pos, G.amp_sq, G.avg_draw, Network.rate,
    Network.draw]
  unfold pull
  rw [redraw f s hx]
  have hp := G.size_pos x (restore G U i s)
  field_simp

lemma inactive (u : ℝ) (f : G.State C → ℝ) (s : Space G U i) (hx : x ∉ U) :
    Forms50.site u (pull U i f) x s = 0 := by
  refine sum_eq_zero fun t ht => ?_
  have h : restore G U i t = restore G U i s := by
    refine Subtype.ext (funext fun y => ?_)
    by_cases he : y = x
    · subst y; simp [restore,hx]
    · simp only [restore, (mem_choices _ _ _).mp ht y he]
  simp [pull,h]

lemma generator (u : ℝ) (f : G.State C → ℝ) (s : Space G U i) :
    Forms50.gen u (pull U i f) s =
      Flags.Secant.Chain.gen G.uniform (G.siteLaw C u) U f (restore G U i s) := by
  rw [Forms50.gen, ← sum_subset (subset_univ U) (fun x _ hx => inactive u f s hx),
    Flags.Secant.Chain.gen, LinearMap.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun _ hx => value u f s hx

lemma weight (u : ℝ) (f : G.State C → ℝ) (s : Space G U i) (w : V → V → ℝ) :
    (∑ x, ∑ y, w x y * (Forms50.site u (pull U i f) x s * Forms50.site u (pull U i f) y s)) =
      Flags.Secant.Adaptive.Fibre.weightAt G.uniform (G.siteLaw C u) U w f (restore G U i s) := by
  rw [Flags.Secant.Adaptive.Fibre.weightAt]
  refine (sum_subset (subset_univ U) (fun x _ hx => ?_)).symm.trans ?_
  · simp only [inactive u f s hx,zero_mul,mul_zero,sum_const_zero]
  refine sum_congr rfl fun x hx => ?_
  refine (sum_subset (subset_univ U) (fun y _ hy => ?_)).symm.trans ?_
  · simp only [inactive u f s hy,mul_zero]
  exact sum_congr rfl fun y hy => by rw [value u f s hx,value u f s hy]

variable (U : Finset V) (i : G.State C)

theorem energy_eq (u : ℝ) (f : G.State C → ℝ) :
    energy u (pull U i f) = 2 * (Fintype.card (Space G U i):ℝ) *
      fibreMean (G.pin U) G.uniform (G.pin U i)
        (Flags.Secant.Adaptive.Fibre.energyAt G.uniform (G.siteLaw C u) U f) := by
  rw [Forms50.first_moment, mul_assoc, ← Pins50.average]
  refine congrArg (2 * ·) (sum_congr rfl fun s _ => ?_)
  rw [generator]; rfl

theorem square_eq (u : ℝ) (f : G.State C → ℝ) :
    Forms50.second u (pull U i f) = (Fintype.card (Space G U i):ℝ) *
      fibreMean (G.pin U) G.uniform (G.pin U i)
        (Flags.Secant.Adaptive.Fibre.squareAt G.uniform (G.siteLaw C u) U f) := by
  rw [Forms50.second, ← Pins50.average]
  refine sum_congr rfl fun s _ => ?_
  rw [generator]; rfl

theorem weighted_eq (u : ℝ) (f : G.State C → ℝ) (w : V → V → ℝ) :
    Forms50.weighted u (pull U i f) w = (Fintype.card (Space G U i):ℝ) *
      fibreMean (G.pin U) G.uniform (G.pin U i)
        (Flags.Secant.Adaptive.Fibre.weightAt G.uniform (G.siteLaw C u) U w f) := by
  rw [Forms50.weighted, ← Pins50.average]
  exact sum_congr rfl fun s _ => weight u f s w

end Transport50
#print axioms Transport50.energy_eq
#print axioms Transport50.square_eq
#print axioms Transport50.weighted_eq
