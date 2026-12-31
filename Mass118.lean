module
public import Stabilizer118

@[expose] public section

/-! The two orientations contribute equal histogram entries. Entries
outside the image contribute no mass and have factorial one. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1200000
variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

omit [Fintype A] [Fintype B] in
theorem outside118 (L : B × Bool ↪ A) (f : I → A) (hs : ∀ i, f i ∈ Set.range L)
    {a : A} (h : a ∉ Set.range L) : hist115 f a = 0 := by
  rw [hist115,card_eq_zero]
  exact eq_empty_iff_forall_notMem.mpr fun i hi =>
    h ((mem_filter.mp hi).2 ▸ hs i)

theorem half118 (e : J × Bool ≃ I) (L : B × Bool ↪ A) (f : I → A)
    (hs : ∀ i, f i ∈ Set.range L)
    (hr : ∀ b, hist115 f (L (b,true)) = hist115 f (L (b,false))) :
    (∑ b, hist115 f (L (b,false))) = Fintype.card J := by
  have total : (∑ a, hist115 f a) = Fintype.card I := by
    have he := (empirical_sum115 f (fun _ => 1)).symm
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at he
    exact_mod_cast he
  have h0 (a : A) (_ : a ∈ univ) (ha : a ∉ univ.map L) : hist115 f a = 0 :=
    outside118 L f hs (fun ⟨b,hb⟩ => ha (mem_map.mpr ⟨b,mem_univ _,hb⟩))
  rw [←sum_subset (subset_univ (univ.map L)) h0,sum_map,Fintype.sum_prod_type,
    ←Fintype.card_congr e,Fintype.card_prod,Fintype.card_bool] at total
  simp only [Fintype.sum_bool,hr,sum_add_distrib] at total
  omega

theorem factor118 (L : B × Bool ↪ A) (f : I → A) (hs : ∀ i, f i ∈ Set.range L)
    (hr : ∀ b, hist115 f (L (b,true)) = hist115 f (L (b,false))) :
    (∏ a, (hist115 f a).factorial) = (∏ b, (hist115 f (L (b,false))).factorial)^2 := by
  have h1 (a : A) (_ : a ∈ univ) (ha : a ∉ univ.map L) :
      (hist115 f a).factorial = 1 := by
    rw [outside118 L f hs (fun ⟨b,hb⟩ => ha (mem_map.mpr ⟨b,mem_univ _,hb⟩)),
      Nat.factorial_zero]
  rw [←prod_subset (subset_univ (univ.map L)) h1,prod_map,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,hr,prod_mul_distrib,sq]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.outside118
#print axioms PaperB.Overlap107.half118
#print axioms PaperB.Overlap107.factor118
