module
public import Can99

@[expose] public section

/-! Clearing and installing a largest remaining target class preserves
the exact bound on the active fraction at every subsequent stage. -/
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Relation ClearBB50

variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {U S Y : Finset V} {A B : Finset C} {s t a : G.State C} {m j : ℕ}

omit [Fintype V] [Fintype C] in
private theorem stage_size99 (hj : j < m) (hA : A.card+j ≤ m)
    (hs : S.card*m ≤ (m-j)*U.card)
    (hy : S.card ≤ A.card*Y.card) (hu : Y ⊆ S) :
    (S \ Y).card*m ≤ (m-(j+1))*U.card := by
  let k := m-(j+1)
  have he : m-j = k+1 := by unfold k; omega
  have hcard : (S \ Y).card + Y.card = S.card := by
    rw [card_sdiff_of_subset hu,Nat.sub_add_cancel (card_le_card hu)]
  have hsmall : (S \ Y).card ≤ k*Y.card := by
    have hh := hy.trans (Nat.mul_le_mul_right Y.card (show A.card ≤ k+1 by omega))
    rw [Nat.add_mul,one_mul] at hh
    omega
  rw [he, ← hcard] at hs
  change (S \ Y).card*m ≤ k*U.card
  apply le_of_mul_le_mul_left _ (Nat.succ_pos k)
  linarith only [Nat.mul_le_mul_left k hs,Nat.mul_le_mul_right m hsmall]

private structure Stage99 (U S : Finset V) (A B : Finset C) (m j : ℕ)
    (s t : G.State C) : Prop where
  subset : S ⊆ U
  palette : A ⊆ B
  count : A.card+j ≤ m
  total : B.card+j = Fintype.card C
  size : S.card*m ≤ (m-j)*U.card
  current : ∀ x ∈ S, s.val x ∈ B
  target : ∀ x ∈ S, t.val x ∈ A
  fixed : ∀ x ∉ S, s.val x = t.val x
  settled : ∀ x ∈ U, x ∉ S → t.val x ∉ B

omit [Fintype V] in
private theorem assign99 (h : S ⊆ U) (i : C)
    (ho : ∀ x ∉ S, a.val x = t.val x)
    (ha : ∀ x ∈ S, a.val x ∈ B.erase i) :
    let Y := group S t.val i
    ∃ b, ReflTransGen (G.move U) a b ∧ (∀ x ∈ Y, b.val x = t.val x) ∧
      ∀ x ∉ Y, b.val x = a.val x := by
  let Y := group S t.val i
  have he : ∀ x ∈ Y, ∀ y ∈ G.nb x, a.val y ≠ t.val x := by
    intro x hx y hy
    by_cases hh : y ∈ S
    · rw [(ClearBB50.mem.mp hx).2]
      exact (mem_erase.mp (ha y hh)).1
    rw [ho y hh]
    exact (t.property x y hy).symm
  refine SetBB50.path (Y:=Y) (τ:=t.val) ((filter_subset _ _).trans h)
    (fun x _ y hh _ => t.property x y hh) (fun x hx y hy _ => he x hx y hy) ?_
  intro T ht hn
  obtain ⟨x,hx⟩ := hn
  exact ⟨x,hx,fun y hy _ => he x (ht hx) y hy⟩

private theorem step99 (h : CanClear99 G U C m) (P : Stage99 U S A B m j s t)
    (hs : S.Nonempty) :
    ∃ S' A' B' b, S' ⊂ S ∧ ReflTransGen (G.move U) s b ∧
      Stage99 U S' A' B' m (j+1) b t := by
  obtain ⟨i,hi,hn,hy⟩ := RatioBB50.largest P.target hs
  have he := P.palette hi
  have hv := card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
  have hw := card_pos.mpr (show B.Nonempty from ⟨i,he⟩)
  have hcount := P.count
  have htotal := P.total
  have hj : j < m := by omega
  have hsettled (x : V) (hx : x ∈ U) (hn : x ∉ S) : s.val x ∉ B := by
    rw [P.fixed x hn]
    exact P.settled x hx hn
  obtain ⟨a,hr,ho',ha⟩ := h S B j s P.subset hj htotal P.size P.current hsettled i he
  have ho (x : V) (hx : x ∉ S) := (ho' x hx).trans (P.fixed x hx)
  obtain ⟨b,hq,hb,hb'⟩ := assign99 P.subset i ho ha
  let Y := group S t.val i
  have hu : Y ⊆ S := filter_subset _ _
  refine ⟨S \ Y,A.erase i,B.erase i,b,?_,hr.trans hq,
    ⟨sdiff_subset.trans P.subset,erase_subset_erase _ P.palette,?_,?_,
      stage_size99 hj hcount P.size hy hu,?_,?_,?_,?_⟩⟩
  · obtain ⟨x,hx⟩ := hn
    exact (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨x,hu hx,fun h => (mem_sdiff.mp h).2 hx⟩
  · rw [card_erase_of_mem hi]
    omega
  · rw [card_erase_of_mem he]
    omega
  · intro x hx
    rw [hb' x (mem_sdiff.mp hx).2]
    exact ha x (mem_sdiff.mp hx).1
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun hz => hn (ClearBB50.mem.mpr ⟨hx,hz⟩),P.target x hx⟩
  · intro x hx
    by_cases hY : x ∈ Y
    · exact hb x hY
    exact (hb' x hY).trans (ho x (fun h => hx (mem_sdiff.mpr ⟨h,hY⟩)))
  intro x hx hn hf
  by_cases hh : x ∈ S
  · exact hn (mem_sdiff.mpr ⟨hh,fun h => (mem_erase.mp hf).1 (ClearBB50.mem.mp h).2⟩)
  exact P.settled x hx hh (mem_erase.mp hf).2

private theorem stage99 (h : CanClear99 G U C m) (P : Stage99 U S A B m j s t) :
    ReflTransGen (G.move U) s t := by
  induction S using Finset.strongInductionOn generalizing A B j s with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨S',A',B',b,hs,hr,hb⟩ := step99 h P hn
      exact hr.trans (ih S' hs hb)
    have he : s = t := Subtype.ext (funext fun x => P.fixed x (fun hx => hn ⟨x,hx⟩))
    rw [he]

theorem route99 (h : CanClear99 G U C m) (ha : A.card ≤ m)
    (ht : ∀ x ∈ U, t.val x ∈ A) (hs : G.pin U s = G.pin U t) :
    ReflTransGen (G.move U) s t := by
  exact stage99 h (S:=U) (A:=A) (B:=univ) (j:=0)
    ⟨Subset.refl _,subset_univ _,ha,card_univ,by simp [Nat.mul_comm],
      fun _ _ => mem_univ _,ht,G.pin_eq.mp hs,fun _ hx hn => (hn hx).elim⟩

theorem join99 (h : CanClear99 G U C m) (ha : A.card ≤ m)
    (ht : ∀ x ∈ U, t.val x ∈ A) (hs : G.pin U s = G.pin U t)
    (he : G.pin U s = G.pin U a) :
    ReflTransGen (G.move U) s a :=
  (route99 h ha ht hs).trans (ReachBB50.back (route99 h ha ht (he.symm.trans hs)))

end PaperB.Clear97
#print axioms PaperB.Clear97.route99
#print axioms PaperB.Clear97.join99
