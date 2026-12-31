module
public import Round70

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


def poly (f : V → ℝ) (j : ℕ) := ∑ S ∈ powersetCard j univ, ∏ x ∈ S, f x

theorem link (f : V → ℝ) (j : ℕ) :
    ∑ S ∈ powersetCard j univ, (∏ x ∈ S, f x) * ∑ y ∈ univ \ S, f y =
    ∑ T ∈ powersetCard (j+1) univ, ∑ _y ∈ T, ∏ x ∈ T, f x := by
  simp only [mul_sum]
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩)
    (fun a _ => ⟨a.1.erase a.2,a.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S,x⟩ h
    obtain ⟨hs,hx⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_insert_of_notMem (mem_sdiff.mp hx).2,(mem_powersetCard.mp hs).2]⟩,
      mem_insert_self _ _⟩
  · rintro ⟨T,x⟩ h
    obtain ⟨ht,hx⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_erase_of_mem hx,(mem_powersetCard.mp ht).2];simp⟩,
      mem_sdiff.mpr ⟨mem_univ _,notMem_erase _ _⟩⟩
  · rintro ⟨S,x⟩ h
    have hx : x ∉ S := (mem_sdiff.mp (mem_sigma.mp h).2).2
    simp [hx]
  · rintro ⟨T,x⟩ h
    have hx : x ∈ T := (mem_sigma.mp h).2
    simp [hx]
  rintro ⟨S,x⟩ h
  have hx : x ∉ S := (mem_sdiff.mp (mem_sigma.mp h).2).2
  simp [hx,mul_comm]
#print axioms link

end Moment70
