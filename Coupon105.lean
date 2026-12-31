module
public import Frame105

@[expose] public section

/-! Keep the full missing-colour mean in the coupon estimate.
   In particular the loss from the row price is applied before the
   comparison with the list scale b. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Independent44 Rare44
open AtomBudget50 Long50 SparseS50 SelectS50 RowS50
open Draw44 (expect)
namespace High105
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {x y : V} {ℓ b R B : ℝ}

section
open Coupon Root44 Atom50
variable {q r u : ℝ}

lemma coupon_size105 (hl : 1 ≤ ℓ) (hR : 1 ≤ R) (hq : 0 < q) (hr : 0 < r) (hr' : r ≤ ℓ)
    (hb : 0 ≤ b) (hM : 100*b*exp (4*R) ≤ q*exp (-r)) (hh : (q-u)*ℓ ≤ q/1000) :
    q*r + 2 * (q*R) ≤ u * (r+4*R) ∧
    4 * (30/100*b) ≤ u * exp (-(r+4*R)) := by
  have hh' : (q-u)*r ≤ q/1000 ∧ q-u ≤ q/1000 := by
    rcases le_total 0 (q-u) with h|h
    · exact ⟨(mul_le_mul_of_nonneg_left hr' h).trans hh,
        (le_mul_of_one_le_right h hl).trans hh⟩
    exact ⟨(mul_nonpos_of_nonpos_of_nonneg h hr.le).trans (by positivity),
      h.trans (by positivity)⟩
  refine ⟨?_,?_⟩
  · linarith only [hh'.1,mul_le_mul_of_nonneg_right hh'.2 (by linarith : 0 ≤ R),
      mul_le_mul_of_nonneg_left hR hq.le,hq]
  have h1 : q/2 ≤ u := by linarith [hh'.2]
  rw [neg_add,exp_add,exp_neg (4*R),← div_eq_mul_inv,← mul_div_assoc,
    le_div_iff₀ (exp_pos _)]
  linarith only [hM,mul_le_mul_of_nonneg_right h1 (exp_pos (-r)).le,
    mul_nonneg hb (exp_pos (4*R)).le]

lemma short_root105 {A : Finset V} (H : Frame G L ℓ b) (hR : 1 ≤ R)
    (hM : 100*b*exp (4*R) ≤ (Fintype.card C:ℝ)*exp (-(exp ℓ/Fintype.card C)))
    (hi : Indep G A) (hy : A ⊆ G.nb y) (s : LState G L)
    (hk : ((G.nb y \ A).card:ℝ) ≤ 1 + exp ℓ / ℓ^3)
    (ha : ∀ v ∈ A, 1 / ((act L s v).card:ℝ) ≤ 1/2)
    (hp : ∑ v ∈ A, MomentG50.price s v ≤ exp ℓ * R / ℓ) :
    (experiment L A 0).hit (fun t => Frame45.short L b t y) s ≤ exp (-(30/100*b)) := by
  let q := (Fintype.card C:ℝ)
  let r := exp ℓ / q
  let u := ((rootSet L 0 A s y).card:ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr H.hq
  have hr : q*r = exp ℓ := by change q * (exp ℓ / q) = _; field_simp
  have hd : exp ℓ ≤ q*ℓ := hr.symm.trans_le (mul_le_mul_of_nonneg_left H.ratio hq.le)
  have h0 : 0 < ℓ := by linarith only [H.min]
  have hb : 0 < b := by linarith only [H.scale,h0]
  have hh : (q-u)*ℓ ≤ q/1000 := by
    refine AtomBudget50.room H.min hd ?_
    have he := card_rootSet L 0 (A:=A) s y
    simp only [skips,skip,Nat.not_lt_zero,filter_false,card_empty,add_zero] at he
    have he' : ((L y).card:ℝ) ≤ u + ((G.nb y \ A).card:ℝ) := by unfold u; exact_mod_cast he
    have hb : ((univ \ L y).card:ℝ) + ((L y).card:ℝ) = q := by
      unfold q
      exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ (L y))).trans card_univ
    linarith only [hk,H.bans y,he',hb]
  obtain ⟨hcost,hsize⟩ := coupon_size105 (by linarith [H.min] : 1 ≤ ℓ)
    hR hq (show 0 < r from div_pos (exp_pos _) hq) H.ratio hb.le hM hh
  unfold Frame45.short
  rw [Marked44.hit_act_run L 0 hi hy]
  refine RareS50.exponential _ _ (r+4*R) _ (by positivity) ?_ ?_ hsize
  · intro p hp i
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact (list_cap s v i).trans (ha v (mem_toList.mp hv))
  have hh' : (A.card:ℝ) ≤ exp ℓ := (Nat.cast_le.mpr (card_le_card hy)).trans (H.deg y)
  have hsum : collision (Marked44.qs L 0 A s) ≤ q*R := by
    rw [Marked44.qs,Draw44.collision_unif,← List.sum_toFinset _ A.nodup_toList,A.toList_toFinset]
    simp only [eff0]
    refine hp.trans ?_
    rw [div_le_iff₀ h0]
    linarith only [mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ R)]
  rw [show (Marked44.qs L 0 A s).length = A.card from (List.length_map _).trans A.length_toList]
  exact (add_le_add (hh'.trans_eq hr.symm) (mul_le_mul_of_nonneg_left hsum
    (by norm_num : (0:ℝ) ≤ 2))).trans hcost

end

section
open MomentG50 RowsG50
theorem price_row105 (H : Frame G L ℓ b) (hB : 0 ≤ B)
    (hM : 100*b*exp (4*(B+1)) ≤ (Fintype.card C:ℝ)*exp (-(exp ℓ/Fintype.card C)))
    (s : LState G L) (x y : V) (hk : RowsG50.good B ℓ s y) :
    (Fibre44.redraw (TestG50.lab G L x 0 y)).hit (fun t => Frame45.short L b t y) s ≤ 1/ℓ^20 := by
  have h0 : 0 < ℓ := by linarith only [H.min]
  let S := Shape45.S G y y x
  let A := S.filter (fun z => ¬MomentG50.single s z)
  let D := S \ A
  have hs : A ⊆ S := filter_subset _ _
  have hi : Indep G S := Shape45.S_indep G y y x
  have he : A ∪ D = S := union_sdiff_of_subset hs
  have hd : Disjoint A D := disjoint_sdiff_self_right
  have hI : Indep G (A ∪ D) := he.symm ▸ hi
  have hA : Indep G A := Split45.indep_mono hi hs
  have hD : Indep G D := Split45.indep_mono hI subset_union_right
  have hy' : A ⊆ G.nb y := hs.trans (Shape45.S_sub G y y x)
  have cnt : ((G.nb y \ A).card:ℝ) ≤ 1 + exp ℓ / ℓ^3 := by
    let T := (G.nb y).filter (MomentG50.single s)
    have sub : G.nb y \ A ⊆ (G.nb y \ S) ∪ T := by
      intro z hz
      obtain ⟨hz,ha⟩ := mem_sdiff.mp hz
      by_cases h : z ∈ S
      · exact mem_union_right _ (mem_filter.mpr ⟨hz,of_not_not fun e =>
          ha (mem_filter.mpr ⟨h,e⟩)⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
    have h1 : ((G.nb y \ A).card:ℝ) ≤ 4 + (T.card:ℝ) := by
      exact_mod_cast ((card_le_card sub).trans (card_union_le _ _)).trans
        (Nat.add_le_add_right (BandSimple103.cost G y y x H.ball.1) _)
    have h2 : 6 ≤ exp ℓ/ℓ^3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [MarginU50.power H.min (by decide : 3 ≤ 100),show 0 ≤ ℓ^3 by positivity]
    have hm := hk.1
    simp only [RowsG50.singleton,excess,not_lt,ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hm
    have h3 : (T.card:ℝ) ≤ exp ℓ/ℓ^3 / 2 := by rw [div_div,mul_comm (ℓ^3)]; exact hm
    linarith only [h1,h2,h3]
  have power : exp (-(30/100*b)) ≤ 1/ℓ^20 := by
    rw [exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    norm_num
    linarith only [H.scale,Real.log_le_sub_one_of_pos h0,h0]
  change expect (experiment (G:=G) L S 0)
    (fun t => ind (Frame45.short L b t y)) s ≤ _
  rw [← he,Split45.split_expect L 0 hI hd]
  refine Forecast45.supp_avg _ ((experiment L D 0).nonneg s)
    ((experiment L D 0).stochastic s) (fun t ht => ?_)
  have eq (z : V) (hz : z ∈ A) : act L t z = act L s z :=
    act_congr L hi (hs hz) (fun w hw => (Root44.support L 0 hD ht).1 w
      (fun e => hw (mem_sdiff.mp e).1))
  refine (short_root105 H (by linarith : 1 ≤ B+1) hM hA hy' t cnt ?_ ?_).trans power
  · intro z hz
    rw [eq z hz]
    have hp : 1 < (act L s z).card := lt_of_not_ge (mem_filter.mp hz).2
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  refine le_trans (b:=∑ z ∈ A, price s z) ?_ ((sum_le_sum_of_subset_of_nonneg
    hy' (fun z _ _ => (MomentG50.bounds s z).1.le)).trans (le_of_not_gt hk.2))
  exact (sum_congr rfl fun z hz => by rw [price,price,eq z hz]).le

end

end High105
#print axioms High105.coupon_size105
#print axioms High105.short_root105
#print axioms High105.price_row105
