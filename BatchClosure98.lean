module
public import Greedy97

@[expose] public section

/-! A closure can be built by a single pass through the ranks in
decreasing order. The whole serial remainder is included at the start,
so edges into that set never increase the count. -/
open scoped Classical
namespace PaperB.Clear97
open Finset

variable {V : Type*}

private theorem cost_step (n B d j : ℕ) :
    n*(1+(if j ≤ 1 then d else B))*(1+B)^(j-2)*(1+d)^(min j 2) =
      n*(1+B)^(j+1-2)*(1+d)^(min (j+1) 2) := by
  by_cases h : j ≤ 1
  · rw [ite_eq_left h,show j-2 = 0 by omega,show j+1-2 = 0 by omega,
      show min j 2 = j by omega,show min (j+1) 2 = j+1 by omega,pow_succ]
    ring
  · rw [ite_eq_right h,show j+1-2 = (j-2)+1 by omega,
      show min (j+1) 2 = min j 2 by omega,pow_succ]
    ring

/-- Close an intermediate batch whose sites of rank at least l
already have all their outgoing neighbours in the batch. -/
private theorem descend (R S : Finset V) (arrows : V → Finset V) (rank : V → ℕ)
    (B d : ℕ) (hinside : ∀ x ∈ S, arrows x ⊆ S)
    (hdown : ∀ x ∈ S, ∀ y ∈ arrows x, y ∉ R → rank y < rank x)
    (hfan : ∀ x ∈ S, (arrows x).card ≤ if rank x ≤ 1 then d else B)
    (l : ℕ) (U : Finset V) (hr : R ⊆ U) (hu : U ⊆ S)
    (hh : ∀ x ∈ U, l ≤ rank x → arrows x ⊆ U) :
    ∃ W : Finset V, U ⊆ W ∧ W ⊆ S ∧ (∀ x ∈ W, arrows x ⊆ W) ∧
      W.card ≤ U.card*(1+B)^(l-2)*(1+d)^(min l 2) := by
  induction l generalizing U with
  | zero => exact ⟨U,Subset.refl _,hu,fun x hx => hh x hx (Nat.zero_le _),by simp⟩
  | succ j ih =>
    let X := U.filter (fun x => rank x = j)
    let Y := U ∪ X.biUnion arrows
    have huY : U ⊆ Y := subset_union_left
    have hY : Y ⊆ S := by
      intro y hy
      rcases mem_union.mp hy with hy|hy
      · exact hu hy
      obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp hy
      exact hinside x (hu (mem_filter.mp hx).1) hxy
    have hclosed (y : V) (hy : y ∈ Y) (hjy : j ≤ rank y) : arrows y ⊆ Y := by
      have hyU : y ∈ U := by
        rcases mem_union.mp hy with h|h
        · exact h
        obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp h
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        by_contra hn
        exact (not_lt_of_ge hjy) ((hdown x (hu hx) y hxy (fun hyR => hn (hr hyR))).trans_eq he)
      rcases eq_or_lt_of_le hjy with h|h
      · intro z hz
        exact mem_union_right _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨hyU,h.symm⟩,hz⟩)
      exact (hh y hyU h).trans huY
    have hsize : Y.card ≤ U.card*(1+(if j ≤ 1 then d else B)) := by
      have hb (x : V) (hx : x ∈ X) : (arrows x).card ≤ if j ≤ 1 then d else B := by
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        simpa only [he] using hfan x (hu hx)
      have hs := (card_biUnion_le (s:=X) (t:=arrows)).trans (sum_le_sum hb)
      rw [sum_const,smul_eq_mul] at hs
      rw [Nat.mul_add, Nat.mul_one]
      exact (card_union_le U (X.biUnion arrows)).trans
        (Nat.add_le_add_left (hs.trans (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ U)))) _)
    obtain ⟨W,hW,hS,he,hc⟩ := ih Y (hr.trans huY) hY hclosed
    refine ⟨W,huY.trans hW,hS,he,hc.trans ?_⟩
    rw [← cost_step]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsize)

theorem batch_closure (J R S : Finset V) (arrows : V → Finset V) (rank : V → ℕ)
    (M B d : ℕ) (hJ : J ⊆ S) (hR : R ⊆ S)
    (hinside : ∀ x ∈ S, arrows x ⊆ S) (hserial : ∀ x ∈ R, rank x = M+2)
    (hrest : ∀ x ∈ S, x ∉ R → rank x < M+2)
    (hdown : ∀ x ∈ S, x ∉ R → ∀ y ∈ arrows x, y ∉ R → rank y < rank x)
    (hearly : ∀ x ∈ S, rank x ≤ 1 → (arrows x).card ≤ d)
    (hlate : ∀ x ∈ S, 1 < rank x → (arrows x).card ≤ B) :
    ∃ W : Finset V, J ⊆ W ∧ W ⊆ S ∧ (∀ x ∈ W, arrows x ⊆ W) ∧
      W.card ≤ (J.card+R.card)*(1+B)^(M+1)*(1+d)^2 := by
  have hfall (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ arrows x) (h : y ∉ R) :
      rank y < rank x := by
    by_cases hr : x ∈ R
    · rw [hserial x hr]
      exact hrest y (hinside x hx hy) h
    exact hdown x hx hr y hy h
  have hfan (x : V) (hx : x ∈ S) : (arrows x).card ≤ if rank x ≤ 1 then d else B := by
    split
    · exact hearly x hx (by assumption)
    · exact hlate x hx (by omega)
  have hsub : J ∪ R ⊆ S := union_subset hJ hR
  have htop (x : V) (hx : x ∈ J ∪ R) (h : M+3 ≤ rank x) : arrows x ⊆ J ∪ R := by
    by_cases hr : x ∈ R
    · have := hserial x hr
      omega
    have := hrest x (hsub hx) hr
    omega
  obtain ⟨W,hw,hs,he,hc⟩ := descend R S arrows rank B d hinside hfall hfan
    (M+3) (J ∪ R) subset_union_right hsub htop
  refine ⟨W,subset_union_left.trans hw,hs,he,hc.trans ?_⟩
  rw [show M+3-2 = M+1 by omega, show min (M+3) 2 = 2 by omega]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_union_le J R))

end PaperB.Clear97
#print axioms PaperB.Clear97.batch_closure
