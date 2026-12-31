module
public import RealizeE50

@[expose] public section

/-! The full product of factors for one colour is at most its
miss probability on the retained neighbours. A positive product
excludes every pinned or skipped blocker. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open Root44 Marked44
namespace ProductE50
set_option maxHeartbeats 1900000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V}
  {L : V → Finset C} {x v y : V} {a i : C} {m k k₀ N : ℕ} {ℓ b p : ℝ}

open PlanE50 RealizeE50

def kept (d : Plan G C) (v : V) := Shape45.S (cut d) v v d.mark

def removed (d : Plan G C) (v : V) :=
  insert d.ban ((((cut d).nb v) \ kept d v).image d.state.val)

variable {d : Plan G C} {s : space d L}

omit [Fintype V] in
lemma unit (d : Plan G C) (m : ℕ) (i : C) (A : Finset V) :
    (∏ y ∈ A, d.factor m i y) ≤ 1 := by
  refine (prod_le_prod₀ (g:=fun _ => (1:ℝ)) (fun y _ => (d.probability m i y).1)
    (fun y _ => (d.probability m i y).2)).trans_eq ?_
  simp

variable (h : Matches d s)
include h

lemma miss (m : ℕ) (v : V) (i : C) :
    (∏ y ∈ G.nb v, d.factor m i y) ≤ Coupon.miss (qs L m (kept d v) s) i := by
  let A := kept d v
  have ha : A ⊆ G.nb v := (Shape45.S_sub _ _ _ _).trans ((Column50.induced G d.pins).1 _)
  rw [← prod_sdiff ha]
  refine (mul_le_of_le_one_left (prod_nonneg (fun y _ => (d.probability m i y).1))
    (unit d m i _)).trans_eq ?_
  rw [Coupon.miss,Marked44.qs,List.map_map,← List.prod_toFinset _ A.nodup_toList,
    A.toList_toFinset]
  exact prod_congr rfl fun y hy => RealizeE50.step h hy m i

lemma root (hv : v ∉ d.pins) (hi : i ∉ removed d v)
    (he : 0 < ∏ y ∈ G.nb v, d.factor m i y) :
    i ∈ rootSet L m (kept d v) s v := by
  have hn : i ≠ d.ban := fun e => hi (mem_insert.mpr (Or.inl e))
  rw [mem_rootSet,h.lists v hv i]
  refine ⟨⟨fun y hy hu => d.fixed (Or.inl hu) hy he,fun _ => hn⟩,?_,?_⟩
  · intro y hy eq
    have hc := (Free45.mem_cut G).mp (mem_sdiff.mp hy).1
    exact hi (mem_insert_of_mem (mem_image.mpr ⟨y,hy,(h.same y hc.2.1).trans eq.symm⟩))
  intro y hy
  obtain ⟨hy,hs⟩ := (mem_skips L m).mp hy
  have hc := (Free45.mem_cut G).mp (Shape45.S_sub _ _ _ _ hy)
  have hf : d.frozen m y := Or.inr (Or.inr (by rw [← RealizeE50.names h hc.2.1]; exact hs))
  rw [← h.same y hc.2.1]
  exact d.fixed hf hc.2.2 he

lemma point (m : ℕ) (hv : v ∉ d.pins) (i : C) :
    (∏ y ∈ G.nb v, d.factor m i y) ≤
      Xm L m (kept d v) s v i + ind (i ∈ removed d v) := by
  have hp : 0 ≤ Xm L m (kept d v) s v i := by
    unfold Xm
    exact ite_nonneg (Coupon.bounds _ _).1 le_rfl
  by_cases hi : i ∈ removed d v
  · rw [ind_pos hi]
    exact (unit d m i _).trans (le_add_of_nonneg_left hp)
  rw [ind_neg hi,add_zero]
  by_cases he : 0 < ∏ y ∈ G.nb v, d.factor m i y
  · rw [Xm,ite_eq_left (root h hv hi he)]
    exact miss h _ _ _
  exact (le_of_not_gt he).trans hp

theorem score (H : Frame45.Frame (cut d) L ℓ b) (m : ℕ) (hv : v ∉ d.pins) :
    d.score m v ≤ DeviationD50.forecast m d.mark v s + 5 := by
  have ht := sum_le_sum (s:=univ) fun i _ => point h m hv i
  rw [sum_add_distrib,sum_Xm] at ht
  refine ht.trans (add_le_add le_rfl ?_)
  have he : (∑ i, ind (i ∈ removed d v)) = ((removed d v).card:ℝ) := by
    simpa [mass] using mass_eq_card (fun i => i ∈ removed d v)
  rw [he]
  have h1 := (Shape45.cost_unicyclic (cut d) v v d.mark (H.ball v)).2
  have h2 : (removed d v).card ≤ 5 := (card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans h1) 1)
  exact_mod_cast h2

end ProductE50
#print axioms ProductE50.point
#print axioms ProductE50.score
