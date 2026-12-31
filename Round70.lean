module
public import Product70

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Moment70
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Rare44 ScopeH50 CutsC50 GraphY50 EdgesT50
open CompareZ50 MultiplicityP50
variable {G : Network V} {A B S T : Finset V} {D : Links V}
  {d n m k p j : ℕ} {ℓ a b u t v ε : ℝ}


def select (T : Finset V) (L : ℝ) (x : V) := if x ∈ T then L else 0

theorem lowest (hk : 0 < k) (hn : k ≤ Fintype.card V) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    ∃ T : Finset V, T.card = k ∧ ∃ a : ℝ, 0 ≤ a ∧
      (∀ x ∈ T, w x ≤ a) ∧ ∀ x ∉ T, a ≤ w x := by
  obtain ⟨I,hI,hi⟩ := exists_subset_card_eq (s:=univ (α:=V)) (by simpa using hn)
  obtain ⟨T,ht,hm⟩ := exists_min_image (powersetCard k (univ (α:=V)))
    (fun S => ∑ y ∈ S, w y) ⟨I,mem_powersetCard.mpr ⟨hI,hi⟩⟩
  have he := (mem_powersetCard.mp ht).2
  obtain ⟨x,hx,hb⟩ := exists_max_image T w (card_pos.mp (he.symm ▸ hk))
  refine ⟨T,he,w x,hw x,hb,?_⟩
  intro y hy
  have hz : y ∉ T.erase x := fun h => hy (mem_of_mem_erase h)
  have ht' : (insert y (T.erase x)).card = k := by
    rw [card_insert_of_notMem hz,card_erase_of_mem hx,he];omega
  have h := hm _ (mem_powersetCard.mpr ⟨subset_univ _,ht'⟩)
  rw [sum_insert hz] at h
  linarith only [h,add_sum_erase T w hx]

theorem cheap (hk : 0 < k) (hn : k ≤ Fintype.card V) (w y : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hy : ∀ x, 0 ≤ y x) (hy' : ∀ x, y x ≤ L)
    (hs : k*L ≤ ∑ x, y x) :
    ∃ T : Finset V, T.card = k ∧ ∑ x, w x*select T L x ≤ ∑ x, w x*y x := by
  obtain ⟨T,he,a,ha,hin,hout⟩ := lowest hk hn w hw
  have h (x : V) : w x * select T L x ≤ w x*y x + a*select T L x - a*y x := by
    unfold select
    split
    · rename_i hx; nlinarith only [mul_nonneg (sub_nonneg.mpr (hin x hx))
        (sub_nonneg.mpr (hy' x))]
    rename_i hx
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hout x hx)) (hy x)]
  have h' := sum_le_sum (s:=univ) fun x _ => h x
  have hu : ∑ x, select T L x = k*L := by
    unfold select
    rw [←sum_filter,sum_const,filter_mem_eq_inter,univ_inter,he,nsmul_eq_mul]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,hu] at h'
  exact ⟨T,he,by linarith only [h',mul_le_mul_of_nonneg_left hs ha]⟩
#print axioms cheap

end Moment70
