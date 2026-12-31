module
public import Pool97

@[expose] public section

open scoped Classical
namespace PaperB.Clear97
open Finset

/-- Give each site the last round in which it is still present. Round
12 represents the whole serial remainder. -/
private theorem last_round {V : Type*} (U : ℕ → Finset V) (x : V) (n : ℕ) :
    ∃ i : ℕ, x ∈ U 0 → i ≤ n ∧ x ∈ U i ∧ (i < n → x ∉ U (i+1)) := by
  induction n with
  | zero => exact ⟨0,fun h => ⟨le_rfl,h,by omega⟩⟩
  | succ n ih =>
    by_cases h : x ∈ U (n+1)
    · exact ⟨n+1,fun _ => ⟨le_rfl,h,by omega⟩⟩
    obtain ⟨i,hi⟩ := ih
    refine ⟨i,fun hx => ?_⟩
    obtain ⟨hle,hmem,hout⟩ := hi hx
    refine ⟨by omega,hmem,fun _ => ?_⟩
    rcases hle.eq_or_lt with he|he
    · rwa [he]
    · exact hout he

theorem batch_order98 {V C : Type*} [DecidableEq C] {G : Network V} {blank b : C}
    {A : V → Finset C} {s : V → C} {S : Finset V} {B : ℕ} {p : ℝ}
    (U : ℕ → Finset V) (hzero : U 0 = S) (hn : ∀ i, U (i+1) ⊆ U i)
    (hearly : ∀ i : ℕ, i < 2 → ∀ x ∈ U i \ U (i+1),
      ∃ M, suitable blank b A 4 x M ∧ blockers G s x M ⊆ S \ U i)
    (hlate : ∀ i : ℕ, 2 ≤ i → i < 12 → ∀ x ∈ U i \ U (i+1),
      ((G.nb x ∩ U i).card:ℝ) ≤ p/2)
    (hs : supply G blank b A s S (U 2) 4 B p)
    (hserial : ∀ W ⊆ U 12, W.Nonempty → ∃ x ∈ W, ((G.nb x ∩ W).card:ℝ) ≤ p/2) :
    ∃ (L : V → Finset C) (r rank : V → ℕ),
      (∀ x ∈ S, suitable blank b A 4 x (L x)) ∧
      (∀ x ∈ S, ∀ y ∈ blockers G s x (L x), y ∈ S ∧ r y < r x) ∧
      (∀ x ∈ U 12, rank x = 12) ∧ (∀ x ∈ S, x ∉ U 12 → rank x < 12) ∧
      (∀ x ∈ S, x ∉ U 12 → ∀ y ∈ blockers G s x (L x), y ∉ U 12 → rank y < rank x) ∧
      (∀ x ∈ S, 1 < rank x → (blockers G s x (L x)).card ≤ B) := by
  have hm : Antitone U := antitone_nat_of_succ_le hn
  have h12 : U 12 ⊆ S := hzero ▸ (show U 12 ⊆ U 0 from hm (by decide))
  have hs' : supply G blank b A s S (U 12) 4 B p :=
    fun W hw => hs W (hw.trans (hm (by decide)))
  obtain ⟨L₀,r₀,h₀⟩ := serial97 hs' hserial (Subset.refl _)
  choose rank hr using fun x => last_round U x 12
  have hrank (x : V) (hx : x ∈ S) := hr x (by rwa [hzero])
  have hend (x : V) (hx : x ∈ U 12) : rank x = 12 := by
    obtain ⟨hl,_,ho⟩ := hrank x (h12 hx)
    exact hl.eq_or_lt.resolve_right fun h => ho h (hm (show rank x+1 ≤ 12 by omega) hx)
  have hlt (x : V) (hx : x ∈ S) (h : x ∉ U 12) : rank x < 12 := by
    obtain ⟨hl,hx',_⟩ := hrank x hx
    exact hl.eq_or_lt.resolve_left fun he => h (he ▸ hx')
  let r := fun x => if x ∈ U 12 then 12 + r₀ x else rank x
  have opt (x : V) : ∃ M, x ∈ S →
      suitable blank b A 4 x M ∧ (1 < rank x → (blockers G s x M).card ≤ B) ∧
      ∀ y ∈ blockers G s x M, y ∈ S ∧ r y < r x := by
    by_cases hx : x ∈ S
    · by_cases hx' : x ∈ U 12
      · obtain ⟨ha,hb,hc,he⟩ := h₀ x hx'
        refine ⟨L₀ x,fun _ => ⟨ha,fun _ => hb,fun y hy => ⟨hc hy,?_⟩⟩⟩
        by_cases hy' : y ∈ U 12
        · simpa only [r,hx',hy',ite_true,add_lt_add_iff_left] using he y hy hy'
        · simp only [r,ite_eq_left hx',ite_eq_right hy']
          exact (hlt y (hc hy) hy').trans_le (Nat.le_add_right _ _)
      have hn' := hlt x hx hx'
      have hxU := mem_sdiff.mpr ⟨(hrank x hx).2.1,(hrank x hx).2.2 hn'⟩
      have pool : ∃ M, suitable blank b A 4 x M ∧
          (1 < rank x → (blockers G s x M).card ≤ B) ∧ blockers G s x M ⊆ S \ U (rank x) := by
        by_cases he : rank x < 2
        · obtain ⟨M,ha,hb⟩ := hearly _ he x hxU
          exact ⟨M,ha,fun h => False.elim (by omega),hb⟩
        have ha : 2 ≤ rank x := by omega
        obtain ⟨M,hM,hb,hc⟩ := hs _ (hm ha) x (hrank x hx).2.1 (hlate _ ha hn' x hxU)
        exact ⟨M,hM,fun _ => hb,hc⟩
      obtain ⟨M,ha,hb,hc⟩ := pool
      refine ⟨M,fun _ => ⟨ha,hb,?_⟩⟩
      intro y hy
      obtain ⟨hyS,hyU⟩ := mem_sdiff.mp (hc hy)
      have hy' : y ∉ U 12 := fun h => hyU (hm hn'.le h)
      refine ⟨hyS,?_⟩
      simp only [r,ite_eq_right hx',ite_eq_right hy']
      exact lt_of_not_ge fun h => hyU (hm h (hrank y hyS).2.1)
    · exact ⟨∅,fun h => False.elim (hx h)⟩
  choose L hL using opt
  refine ⟨L,r,rank,fun x hx => (hL x hx).1,fun x hx => (hL x hx).2.2,
    hend,hlt,?_,fun x hx => (hL x hx).2.1⟩
  intro x hx hx' y hy hy'
  simpa only [r,ite_eq_right hx',ite_eq_right hy'] using ((hL x hx).2.2 y hy).2

end PaperB.Clear97
#print axioms PaperB.Clear97.batch_order98
