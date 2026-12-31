module
public import SwapBO50

@[expose] public section

/-! Identification of the slot statistic with the centred adjacency form. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 PaperB
namespace FormBO50
set_option maxHeartbeats 1900000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p : I → ℝ} {f g : V → ℝ} {X T : Finset V}
    {n d m k h s : ℕ} {ℓ r x y u B z : ℝ}

open TiltBO50 SwapBO50 EdgeBL50 GraphBM50

lemma decompose (G : Network V) (r : ℝ) (f g : V → ℝ) :
    form G r f g = Star53.edges G (fun x y => f x*g y) - r*(∑ x, f x)*(∑ y, g y) := by
  rw [form,Star53.edges,show r * ∑ x, f x = ∑ x, r*f x by rw [mul_sum],sum_mul,
    ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← Fintype.sum_ite_mem (G.nb x) (fun y => f x*g y),mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  unfold matrix
  split <;> ring

lemma edges (w : Slots m → V) (h : Simple w univ) (f g : V → ℝ) :
    Star53.edges (network w) (fun x y => f x*g y) =
      ∑ t, f (w t)*g (w (mate t)) := by
  rw [← sum_fiberwise univ w (fun t => f (w t)*g (w (mate t)))]
  symm
  refine sum_congr rfl fun x _ => ?_
  refine sum_bij (fun t _ => w (mate t)) ?_ ?_ ?_ ?_
  · exact fun t ht => (EdgeBL50.adjacent h).mpr ⟨t,(mem_filter.mp ht).2,rfl⟩
  · intro t ht s hs he
    exact GraphBM50.point h ((mem_filter.mp ht).2.trans (mem_filter.mp hs).2.symm) he
  · intro y hy
    obtain ⟨t,h₁,h₂⟩ := (EdgeBL50.adjacent h).mp hy
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,h₁⟩,h₂⟩
  intro t ht
  rw [(mem_filter.mp ht).2]

omit [Fintype I] in
lemma score_eq (w : Slots m → V) (h : Simple w univ) (a b : I → ℝ) (g : V → I) :
    form (network w) r (a ∘ g) (b ∘ g) =
      score a b (g ∘ w) - r*(∑ x, a (g x))*(∑ x, b (g x)) := by
  rw [decompose,edges w h,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool,add_comm]
  rfl

lemma average (a : I → ℝ) (g : V → I) :
    TiltBO50.E (ModeBE50.empirical (HistBE50.freq g) (Fintype.card V)) a =
      (∑ x, a (g x))/Fintype.card V := by
  rw [HistBE50.collect,sum_div]
  exact sum_congr rfl fun i _ => by rw [ModeBE50.empirical];ring

end FormBO50
#print axioms FormBO50.score_eq
