module
public import JSReserve

@[expose] public section

/-! Comparison between an empty core in the uniform conditional deal
and a failed reserve test for one uniform ranking. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 OrbitBV50
set_option maxHeartbeats 1800000

variable {V : Type} [Fintype V] {q d m k : ℕ}
    {A : Finset (Stub V d)} {C : Stub V d → Label (Fin q)}
    {f : V → Fin q} {H : Finset (Deals V d m)} {R : Finset (Rank (Stub V d))}

def failure (f : V → Fin q) (e : Deals V d m) : Prop :=
  EdgeBL50.Simple (source e) univ ∧ ¬coreAt150 (GraphBM50.network (source e)) f

theorem must_query (cf : ∀ x, (C x).1 = f x.1)
    (cs : ∀ x, C x ≠ (C x).swap)
    (hh : Cell A C H) {e : Deals V d m} (he : e ∈ H) (hb : failure f e)
    (hs : ∀ r ∈ R, safe f C k r → spent A C k f r e)
    {r : Rank (Stub V d)} (hr : r ∈ R) (hg : safe f C k r)
    (hx : Nonempty (Stub V d)) :
    ∃ s ∈ A, ∀ u ∈ R, safe f C k u → vulnerable f C k u s.1 := by
  obtain ⟨x⟩ := hx
  obtain ⟨z,hz,_⟩ := reserve (cs x) hg (hh.paired e he) (hs r hr hg)
  by_contra! hn
  refine hb.2 ⟨A.image Prod.fst,⟨z.1,mem_image_of_mem _ (in_pool.mp hz).1⟩,?_⟩
  intro v hv i hi
  obtain ⟨s,hs',rfl⟩ := mem_image.mp hv
  obtain ⟨u,hu,hu',hu''⟩ := hn s hs'
  have w : ∃ y ∈ A, y.1 = s.1 ∧ (C y).2 = i := by
    by_contra! hw
    apply hu''
    refine ⟨i,hi,?_⟩
    intro y hy hy'
    have hny : y ∉ A := fun hyA => hw y hyA hy hy'
    rcases hs u hu hu' y hny with hv|hm
    · exact (hu'' (hy ▸ hv)).elim
    exact hm.1
  obtain ⟨y,hy,hy',hy''⟩ := w
  refine ⟨(partner e y).1,mem_image_of_mem _ (hh.live e he y hy),?_,?_⟩
  · apply (EdgeBL50.adjacent hb.1).mpr
    exact ⟨e.symm y,by simpa [source] using hy',rfl⟩
  rw [←cf,hh.paired e he]
  exact hy''

def broken (f : V → Fin q) (C : Stub V d → Label (Fin q)) (k : ℕ)
    (r : Rank (Stub V d)) : Prop := ¬ safe f C k r

theorem compare (cf : ∀ x, (C x).1 = f x.1)
    (cs : ∀ x, C x ≠ (C x).swap) (hx : Nonempty (Stub V d))
    (hh : Cell A C H) (hr : symmetric A C R)
    (hi : ∀ e ∈ H, ∀ r ∈ R, safe f C k r → spent A C k f r e) :
    (H.filter (failure f)).card * R.card ≤
    (R.filter (broken f C k)).card * H.card := by
  induction A using Finset.strongInductionOn generalizing H R with
  | _ A ih =>
  by_cases hd : ∃ e ∈ H, failure f e
  case neg =>
    push Not at hd
    rw [filter_false_of_mem hd,card_empty,zero_mul]
    exact Nat.zero_le _
  obtain ⟨e,he,hb⟩ := hd
  by_cases hw : ∃ r ∈ R, safe f C k r
  case neg =>
    push Not at hw
    rw [filter_true_of_mem (show ∀ r ∈ R, broken f C k r from hw),mul_comm R.card]
    exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  obtain ⟨r,hm,hg⟩ := hw
  obtain ⟨s,hs,hv⟩ := must_query cf cs hh he hb (hi e he) hm hg hx
  have hf := fair_cell hh hs (cs s)
  have hp : (pool A C (C s).swap).Nonempty := ⟨partner e s,hf.1 e he⟩
  refine separate (U:=failure f) (W:=broken f C k) hf (fair_rank hp hr) ?_
  intro t _
  have hsub : (A.erase s).erase t ⊂ A := Finset.ssubset_of_subset_of_ssubset
    (erase_subset _ _) (erase_ssubset hs)
  refine ih _ hsub (next_cell hh s t) (next_rank hp hr s t) ?_
  intro e' he' r' hr' hg'
  obtain ⟨he',ht⟩ := mem_filter.mp he'
  obtain ⟨hr',hw⟩ := mem_filter.mp hr'
  have hw' : (C s).swap ≠ (C s).swap.swap := by
    simpa using (cs s).symm
  have hs' := hi e' he' r' hr' hg'
  obtain ⟨x,hx',hxe⟩ := reserve hw' hg' (hh.paired e' he') hs'
  refine after hs' ht (hv r' hr' hg') ?_
  rw [←hw]
  exact lt_of_le_of_lt (Fin.le_def.mp ((minimum hp r').2 x hx')) hxe

theorem rank_bound (cf : ∀ x, (C x).1 = f x.1)
    (cs : ∀ x, C x ≠ (C x).swap) (hx : Nonempty (Stub V d))
    (hh : Cell univ C H) (k : ℕ) :
    (H.filter (failure f)).card * Fintype.card (Rank (Stub V d)) ≤
    (univ.filter (broken f C k)).card * H.card := by
  rw [←card_univ]
  apply compare cf cs hx hh
  · exact fun _ _ _ _ _ _ _ => mem_univ _
  exact fun _ _ _ _ _ x h => (h (mem_univ x)).elim

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.must_query
#print axioms PaperB.Overlap107.Peel.compare
#print axioms PaperB.Overlap107.Peel.rank_bound
