module
public import Product48
public import SecantFloor

@[expose] public section

/-! Variance comparison on an independent redraw. Conditional entropy
costs at most log q + 4 times the sum of conditional variances at the
singleton redraws, even when some sites are skipped. -/
noncomputable section
open scoped Classical
open Finset Real Flags PaperB Independent44
open Redraw48
namespace Local48
variable {Ω : Type*} [Fintype Ω] {B : ℝ}
set_option maxHeartbeats 1000000

lemma positive (p F : Ω → ℝ) (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1)
    (hfloor : ∀ s, exp (-B) ≤ p s) :
    ent p (fun t => F t ^ 2) ≤ (B+4)*∑ t, p t * (F t - tot p F)^2 := by
  let c := tot p F
  let g t := F t - c
  have mean : ∑ t, p t * g t = 0 := by
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
    exact sub_self c
  have h := entropy_split (p:=p) (u:=fun _ => c) (g:=g)
    (α:=fun _ => 0) (β:=fun _ => 1) hp (fun _ => le_rfl)
    (fun _ => zero_le_one) (fun _ => by norm_num) (fun k => by
      simp_rw [mul_left_comm (p _) (k c 0), ← mul_sum, mean, mul_zero])
  have hu : ent p (fun _ => c^2) = 0 := by simp [ent, tot, ← sum_mul, hs]
  have hh (t : Ω) : c + g t = F t := by unfold g; ring
  simp only [hh, zero_mul, add_zero, hu, zero_add, one_mul] at h
  have h1 := Flags.Secant.entropy_of_atom_floor hp hfloor g
  change ent p (fun t => (g t)^2) ≤ B * tot p (fun t => (g t)^2) at h1
  change _ ≤ (B+4) * tot p (fun t => (g t)^2)
  linarith only [h,h1]

lemma support (p F : Ω → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hfloor : ∀ s, 0 < p s → exp (-B) ≤ p s) :
    ent p (fun t => F t ^ 2) ≤ (B+4)*∑ t, p t * (F t - tot p F)^2 := by
  let S := univ.filter (fun s => 0 < p s)
  have hS (s : ↥S) : 0 < p s := (mem_filter.mp s.2).2
  have sum (f : Ω → ℝ) : ∑ s : ↥S, p s * f s = ∑ s, p s * f s := by
    rw [sum_coe_sort S (fun t => p t * f t)]
    refine sum_subset (subset_univ _) ?_
    intro t ht h
    have hn : ¬ 0 < p t := fun he => h (mem_filter.mpr ⟨ht,he⟩)
    rw [le_antisymm (le_of_not_gt hn) (hp t), zero_mul]
  have hs' : ∑ s : ↥S, p s = 1 := by simpa using (sum (fun _ => 1)).trans (by simpa using hs)
  have h := positive (fun s : ↥S => p s) (fun s => F s) hS hs'
    (fun s => hfloor s (hS s))
  simp only [ent, tot] at h ⊢
  rw [sum F, sum (fun t => F t ^ 2), sum (fun t => plog (F t ^ 2)),
    sum (fun t => (F t - (∑ s, p s * F s))^2)] at h
  exact h

variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  (L : V → Finset C) (m : ℕ)

lemma singleton (F : LState G L → ℝ) (y : V) :
    condEnt (experiment L {y} m) F ≤
      (log (Fintype.card C) + 4) * condVar (experiment L {y} m) F := by
  have hI : Indep G {y} := by
    intro v hv z hz h
    rw [mem_singleton] at hv h
    subst v; subst z
    exact G.loopless y hz
  unfold condEnt condVar
  rw [mul_sum]
  refine sum_le_sum fun s _ => support _ F ((experiment L {y} m).nonneg s)
    ((experiment L {y} m).stochastic s) ?_
  intro t h
  rw [Split45.P_form L m hI, prod_singleton] at h ⊢
  have he : 0 < ((eff L m s y).card : ℝ) := by
    exact_mod_cast card_pos.mpr (Draw44.eff_nonempty L m s y)
  have hq : ((eff L m s y).card : ℝ) ≤ Fintype.card C := by
    exact_mod_cast card_le_univ _
  rw [exp_neg, exp_log (he.trans_le hq)]
  unfold Rare44.ind at *
  split_ifs at h ⊢
  · simpa only [one_div] using one_div_le_one_div_of_le he hq
  · simp at h

/-- Independent active sites are updated with the original cutoff and
conditional entropies are charged to single-site variances. -/
theorem independent (F : LState G L → ℝ) (A : Finset V) (hI : Indep G A) :
    condEnt (experiment L A m) F ≤ (log (Fintype.card C) + 4) *
      ∑ y ∈ A, condVar (experiment L {y} m) F := by
  rw [mul_sum]
  exact (Product48.both L m F A hI).1.trans (sum_le_sum fun y _ => singleton L m F y)

end Local48
#print axioms Local48.support
#print axioms Local48.independent
