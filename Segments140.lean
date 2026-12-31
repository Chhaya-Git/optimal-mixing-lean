module
public import Common139
public import SpacingMain140

@[expose] public section

/-! The integer palettes in the transition band split into two intervals,
with at most one palette between the rate tests. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Results110
set_option maxHeartbeats 1700000
variable {d a b q : ℕ}

open scoped PaperB.ComparedNumerals in
def band140 (d q : ℕ) : Prop :=
  2 ≤ q ∧ |(d:ℝ)/q - (log (d:ℝ) - 2*log (log (d:ℝ)) + log 2)| ≤ 1/10

theorem band140.between (ha : band140 d a) (hb : band140 d b) (h₁ : a ≤ q)
    (h₂ : q ≤ b) : band140 d q := by
  have h : 0 < (a:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) ha.1)
  have h' : 0 < (q:ℝ) := h.trans_le (Nat.cast_le.mpr h₁)
  have h₃ := div_le_div_of_nonneg_left (Nat.cast_nonneg d) h' (Nat.cast_le.mpr h₂)
  have h₄ := div_le_div_of_nonneg_left (Nat.cast_nonneg d) h (Nat.cast_le.mpr h₁)
  exact ⟨ha.1.trans h₁,abs_le.mpr ⟨by linarith only [h₃,(abs_le.mp hb.2).1],
    by linarith only [h₄,(abs_le.mp ha.2).2]⟩⟩

theorem rate_anti140 (hl : 10^36 ≤ log (d:ℝ)) (ha : band140 d a) (hb : band140 d b)
    (h : a ≤ b) : Draw84.rate d b ≤ Draw84.rate d a := by
  rcases h.eq_or_lt with e | h
  · exact e ▸ le_rfl
  have ⟨ha',had⟩ := band135 ha.1 hl ha.2
  have hbd := (band135 hb.1 hl hb.2).2
  have hr := Draw84.band_room (d:=d) (by omega) ha.1 (by linarith only [hl]) ha.2
  have hg := Draw84.palette_spacing (j:=b-1) (by omega) hr (by omega)
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at hg
  have hn : -2 / (((a-1:ℕ):ℝ)+1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact (sub_neg.mp (hg.trans hn)).le

theorem rapid_interval140 (hl : 10^36 ≤ log (d:ℝ)) (hb : band140 d b)
    (hr : Draw84.rate d b ≤ -1/(b:ℝ)) (hq : b ≤ q) (hu : q ≤ 2*d) : Q d q := by
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hb.1)
  have hle : (d:ℝ)/q ≤ (d:ℝ)/b :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg d) hp (Nat.cast_le.mpr hq)
  refine ⟨hb.1.trans hq,hu,?_⟩
  by_cases h : (d:ℝ)/q ≤ log (d:ℝ) - 2*log (log (d:ℝ)) + log 2 - 1/10
  · exact Or.inl h
  have hq' : band140 d q :=
    ⟨hb.1.trans hq,abs_le.mpr ⟨by linarith only [h],by linarith only [hle,(abs_le.mp hb.2).2]⟩⟩
  refine Or.inr ⟨hq'.2,((rate_anti140 hl hb hq' hq).trans hr).trans ?_⟩
  simp only [neg_div]
  exact neg_le_neg (one_div_le_one_div_of_le hp (Nat.cast_le.mpr hq))

theorem segments140 (hl : 10^36 ≤ log (d:ℝ)) (hp : ∃ q, positive137 d q)
    (hn : ∃ q, band140 d q ∧ Draw84.rate d q ≤ -1/(q:ℝ)) :
    ∃ a b, positive137 d a ∧ (band140 d b ∧ Draw84.rate d b ≤ -1/(b:ℝ)) ∧
      (a+1=b ∨ a+2=b) ∧ (∀ q, band140 d q → q ≤ a → positive137 d q) ∧
      (∀ q, b ≤ q → q ≤ 2*d → Q d q) ∧ (a+2=b → Draw84.BetweenTests d (a+1)) := by
  let S := (range (d+1)).filter (positive137 d)
  have hs : ∀ q, positive137 d q → q ∈ S := fun q hq =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (band135 hq.1 hl hq.2.1).2),hq⟩
  have he : S.Nonempty := hp.imp hs
  let a := S.max' he
  let b := Nat.find hn
  have ha : positive137 d a := (mem_filter.mp (S.max'_mem he)).2
  have ha' : band140 d a := ⟨ha.1,ha.2.1⟩
  have hb : band140 d b ∧ Draw84.rate d b ≤ -1/(b:ℝ) := Nat.find_spec hn
  have hbd := (band135 hb.1.1 hl hb.1.2).2
  have h2 := hb.1.1
  have hab : a < b := by
    by_contra! h
    have ht := ha.2.2.trans ((rate_anti140 hl hb.1 ha' h).trans hb.2)
    exact (not_lt.mpr ht) (lt_trans (div_neg_of_neg_of_pos (by norm_num)
      (show 0 < (b:ℝ) by exact_mod_cast (show 0 < b by omega))) (exp_pos _))
  have gap (q : ℕ) (haq : a < q) (hqb : q < b) : Draw84.BetweenTests d q := by
    have hq := ha'.between hb.1 haq.le hqb.le
    refine ⟨by omega,hq.1,by linarith only [hl],hq.2,?_,?_⟩
    · rw [←neg_div]
      exact lt_of_not_ge (fun h => not_le.mpr hqb (Nat.find_min' hn ⟨hq,h⟩))
    exact lt_of_not_ge (fun h => not_le.mpr haq (S.le_max' q (hs q ⟨hq.1,hq.2,h⟩)))
  have hgap : b ≤ a+2 := by
    by_contra! h
    have hh := Draw84.one_palette d (gap (a+1) (by omega) (by omega))
      (gap (a+2) (by omega) h)
    omega
  refine ⟨a,b,ha,hb,by omega,?_,fun _ hq hu => rapid_interval140 hl hb.1 hb.2 hq hu,
    fun heq => gap _ (by omega) (by omega)⟩
  exact fun _ hq hqa => ⟨hq.1,hq.2,ha.2.2.trans (rate_anti140 hl hq ha' hqa)⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.band140.between
#print axioms PaperB.Overlap107.rate_anti140
#print axioms PaperB.Overlap107.rapid_interval140
#print axioms PaperB.Overlap107.segments140
