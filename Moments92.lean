module
public import Read92
public import Single92
public import EdgeLoss92

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Finset Real Rare44 BitsT50 MissT50 HolesT50 EdgesT50

variable {V α : Type*} [Fintype V]

lemma holes_sub (c : V → α) (F : Finset V) (k : V × α) :
    holes c F k ⊆ holes c univ k := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  obtain ⟨hne,hv⟩ := mem_erase.mp hv
  exact mem_image.mpr ⟨v,mem_erase.mpr ⟨hne,
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩⟩,rfl⟩

private lemma holes_size (c : V → α) (F : Finset V) (x : V) (i : α) (h : c x ≠ i) :
    (holes c F (x,i)).card = (bucket c F i).card := by
  have hx : x ∉ bucket c F i := fun he => h (mem_filter.mp he).2
  unfold holes
  rw [card_image_of_injective _ (EdgesT50.inj x), erase_eq_of_notMem hx]

private lemma all_keys (c : V → α) (x : V) (i : α) :
    ∀ e ∈ holes c univ (x,i), e ∈ (keys (univ : Finset V)).toList :=
  HolesT50.inside c (Subset.refl (univ : Finset V)) {i} (x,i) (by simp)

theorem absent_mean (d : ℕ) (hd : 2 ≤ d) (hn : (d:ℝ)^3 ≤ Fintype.card V)
    (c : V → α) (x : V) (i : α) (h : c x ≠ i) (s : Sample V) :
    exp (-((d:ℝ)/Fintype.card V)*(bucket c univ i).card-1) ≤
      mean ((d:ℝ)/Fintype.card V) (keys (univ : Finset V)).toList
        (fun t => ind (miss (holes c univ (x,i)) t)) s := by
  rw [probability (nodup_toList _) (all_keys c x i), holes_size c univ x i h]
  exact edge_loss_nat (by exact_mod_cast hd) hn _ (Nat.cast_le.mpr (card_le_univ _))

theorem sole_mean (d : ℕ) (hd : 2 ≤ d) (hn : (d:ℝ)^3 ≤ Fintype.card V)
    (c : V → α) (F : Finset V) (x : V) (i : α) (h : c x ≠ i) (s : Sample V) :
    (bucket c F i).card * ((d:ℝ)/Fintype.card V) *
      exp (-((d:ℝ)/Fintype.card V)*(bucket c univ i).card-1) ≤
      mean ((d:ℝ)/Fintype.card V) (keys (univ : Finset V)).toList
        (fun t => ind (sole (holes c univ (x,i)) (holes c F (x,i)) t)) s := by
  rw [sole_prob _ _ _ (holes_sub c F (x,i)) _ (nodup_toList _) (all_keys c x i),
    holes_size c F x i h, holes_size c univ x i h]
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hp,hp'⟩ := edge_prob hd' hn
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) hp)
  exact (edge_loss_nat hd' hn (bucket c univ i).card
    (Nat.cast_le.mpr (card_le_univ _))).trans
      (pow_le_pow_of_le_one (sub_nonneg.mpr hp') (sub_le_self _ hp) (Nat.sub_le _ _))

end PaperB.Tables92
#print axioms PaperB.Tables92.holes_sub
#print axioms PaperB.Tables92.absent_mean
#print axioms PaperB.Tables92.sole_mean
