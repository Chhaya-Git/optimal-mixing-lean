module
public import Concentration50Replay

@[expose] public section

/-! A small set of deleted vertices can be coloured with a disjoint reserve palette. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 RangeF50 PaperB TargetBB50
namespace InsertBN50
set_option maxHeartbeats 1900000
variable {V C I : Type*} [Fintype V] [Fintype C] [Fintype I] {G : Network V}
    {S T : Finset V} {n d m k q : ℕ} {ℓ : ℝ}

open CutsC50

theorem vertex (H : Range (Fintype.card V) d (Fintype.card C) ℓ) (spec : Centred45.residual G d)
    (hs : (T.card:ℝ) ≤ Fintype.card V/ℓ^13) (hn : T.Nonempty) :
    ∃ x ∈ T, ((G.nb x ∩ T).card:ℝ) < (Fintype.card C:ℝ)/50 := by
  by_contra! hf
  have hp : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have he : (T.card:ℝ)*(Fintype.card C/50) ≤ edges G T T := by
    have hh := sum_le_sum hf
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh
  have hu : (Fintype.card C:ℝ)/100*T.card ≤
      edges G T T - (d:ℝ)/Fintype.card V*T.card*T.card := by
    linarith only [he,mul_le_mul_of_nonneg_right (DegreeBB50.background H hs) hp.le]
  have hv := (pow_le_pow_left₀ (by positivity) hu 2).trans (SpectralP50.pairing spec T T)
  linarith only [hv,mul_lt_mul_of_pos_right (DegreeBB50.square H) (pow_pos hp 2)]


lemma reserve (H : Range n d q ℓ) : (q:ℝ)/50 < (↑(q/20:ℕ):ℝ) := by
  have hq : 1000 ≤ q := by
    exact_mod_cast (show 1000 ≤ (q:ℝ) by linarith [H.large,H.data.hl])
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<50)]
  exact_mod_cast (show q < q/20*50 by omega)

theorem insert (H : Range (Fintype.card V) d (Fintype.card C) ℓ)
    (spec : Centred45.residual G d) (hs : (S.card:ℝ) ≤ Fintype.card V/ℓ^13)
    (hI : Fintype.card I ≤ PaletteBK50.count (Fintype.card C))
    (g : V → I) (hg : PartialZ50.proper G Sᶜ g) : Small G C := by
  let J := Fin (Fintype.card C/20)
  have hp : 0 < Fintype.card J := by
    rw [show Fintype.card J = Fintype.card C/20 by simp [J]]
    exact Nat.cast_pos (α:=ℝ) |>.mp ((by positivity : 0 ≤ (Fintype.card C:ℝ)/50).trans_lt (reserve H))
  let _ : Nonempty J := Fintype.card_pos_iff.mp hp
  have he (T : Finset V) (ht : T ⊆ S) (hn : T.Nonempty) :
      ∃ x ∈ T, (G.nb x ∩ T).card < (univ : Finset J).card := by
    obtain ⟨x,hx,h⟩ := vertex H spec ((Nat.cast_le.mpr (card_le_card ht)).trans hs) hn
    refine ⟨x,hx,?_⟩
    rw [card_univ,show Fintype.card J = Fintype.card C/20 by simp [J]]
    exact Nat.cast_lt.mp (h.trans (reserve H))
  obtain ⟨f,hf,_⟩ := PartialZ50.greedy (G:=G) (L:=fun _ => (univ : Finset J)) he
  have hv : 4*Fintype.card (I ⊕ J) ≤ 3*Fintype.card C := by
    rw [Fintype.card_sum,show Fintype.card J = Fintype.card C/20 by simp [J]]
    unfold PaletteBK50.count at hI
    omega
  refine PathsBB50.of_colouring hv ⟨(fun x => if x ∈ S then Sum.inr (f x) else Sum.inl (g x)),?_⟩
  intro x y hy
  by_cases hx : x ∈ S <;> by_cases hz : y ∈ S <;> simp [hx,hz]
  · exact hf _ hx _ hy hz
  exact hg _ (mem_compl.mpr hx) _ hy (mem_compl.mpr hz)

end InsertBN50
#print axioms InsertBN50.insert
