module
public import Main152

@[expose] public section

/-! The exponential growth factor expressed using a finite surjection count.
Adjacent endpoints determine the largest palette passing the strict test. -/
noncomputable section
namespace PaperB.Overlap107
open Real

open scoped PaperB.ComparedNumerals in
def factor153 (d q : ℕ) : ℝ :=
  (q:ℝ) * (1-1/(q:ℝ)) ^ ((d:ℝ)/2) * Results110.coverFraction d q

theorem factor_eq153 {d q : ℕ} (hq : 2 ≤ q) (hp : 0 < Results110.coverFraction d q) :
    factor153 d q = exp (Draw84.rate d q) := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hq₀ := zero_lt_one.trans hq'
  have h : 0 < 1 - 1/(q:ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ hq₀).mpr (by simpa using hq'))
  rw [factor153,Real.rpow_def_of_pos h,rate135 hq,exp_add,exp_log hp,exp_add,exp_log hq₀,
    mul_comm (log (1-1/(q:ℝ)))]

theorem bracket153 {d a b : ℕ} (hl : 10^36 ≤ log (d:ℝ)) (e : endpoints140 d a b) :
    (a:ℝ) < d/(log d - 2*log (log d) + log 2) ∧ 1 < factor153 d a ∧
    ∀ q : ℕ, b ≤ q → (q:ℝ) ≤ d/(log d - 2*log (log d) + log 2) → factor153 d q < 1 := by
  have ha : positive137 d a := e.lower.1
  have hb : negative140 d b := e.upper.1
  have hd : 0 < d :=
    lt_of_lt_of_le (lt_of_lt_of_le (by decide : 0 < 2) ha.1) (band135 ha.1 hl ha.2.1).2
  have hfac (q : ℕ) (h : band140 d q) : factor153 d q = exp (Draw84.rate d q) :=
    factor_eq153 h.1 (Results110.positive_in_band hd h.1 (by linarith only [hl]) h.2)
  refine ⟨Nat.lt_ceil.mp (lt_of_lt_of_le (order140 hl ha hb) (e.upper_le hl)),?_,?_⟩
  · rw [hfac a ⟨ha.1,ha.2.1⟩]
    exact Real.one_lt_exp_iff.mpr ((exp_pos _).trans_le ha.2.2)
  intro q hq hq'
  have hu : q ≤ ⌈(d:ℝ)/(log d - 2*log (log d) + log 2)⌉₊ :=
    Nat.cast_le.mp (hq'.trans (Nat.le_ceil _))
  have hband := hb.1.between (upper_exists140 hl).1 hq hu
  rw [hfac q hband,exp_lt_one_iff]
  exact lt_of_le_of_lt ((rate_anti140 hl hb.1 hband hq).trans hb.2)
    (div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr
      (lt_of_lt_of_le (by decide : 0 < 2) hb.1.1)))

theorem exact153 {d a b : ℕ} (hl : 10^36 ≤ log (d:ℝ)) (e : endpoints140 d a b)
    (ha : a+1=b) :
    IsGreatest {q : ℕ | 2 ≤ q ∧ (q:ℝ) ≤ d/(log d - 2*log (log d) + log 2) ∧
      1 < factor153 d q} a := by
  obtain ⟨hc,hp,hu⟩ := bracket153 hl e
  refine ⟨⟨e.lower.1.1,hc.le,hp⟩,?_⟩
  intro q hq
  by_contra! h
  exact (hu q (by omega) hq.2.1).not_ge hq.2.2.le

/-- At a two-step gap a single additional factor test determines the
analytic maximum. This does not settle connectivity at the intermediate palette. -/
theorem middle_factor153 {d a b : ℕ} (hl : 10^36 ≤ log (d:ℝ)) (e : endpoints140 d a b)
    (ha : a+2=b) :
    IsGreatest {q : ℕ | 2 ≤ q ∧ (q:ℝ) ≤ d/(log d - 2*log (log d) + log 2) ∧
      1 < factor153 d q} (if 1 < factor153 d (a+1) then a+1 else a) := by
  obtain ⟨hc,hp,hu⟩ := bracket153 hl e
  have hmid : ((a+1:ℕ):ℝ) < d/(log d - 2*log (log d) + log 2) :=
    Nat.lt_ceil.mp (lt_of_lt_of_le (by omega : a+1 < b) (e.upper_le hl))
  constructor
  · split
    · next h => exact ⟨e.lower.1.1.trans (Nat.le_succ _),hmid.le,h⟩
    · exact ⟨e.lower.1.1,hc.le,hp⟩
  intro q hq
  have hlt : q < b := lt_of_not_ge (fun h => (hu q h hq.2.1).not_ge hq.2.2.le)
  split
  · omega
  · next h =>
      have hm : q ≠ a+1 := by
        intro heq
        exact h (heq ▸ (show 1 < factor153 d q from hq.2.2))
      omega

end PaperB.Overlap107
#print axioms PaperB.Overlap107.factor_eq153
#print axioms PaperB.Overlap107.bracket153
#print axioms PaperB.Overlap107.exact153
#print axioms PaperB.Overlap107.middle_factor153
