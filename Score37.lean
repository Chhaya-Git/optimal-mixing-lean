module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# From local score spacings to an integer threshold

The real-valued score is abstract.  The input inequalities are the two
strict adjacent differences in Paper B §6.  No estimates of coverage
probabilities or connectivity of random graphs are assumed implicitly.
Degree intervals in the counting result may depend on the palette.
-/
noncomputable section
namespace PaperB.Score

/-- The tolerance for the test at palette size q. -/
def width (q : ℕ) : ℝ := 1 / (q : ℝ)

/-- Neither of the two inclusive score tests settles this value. -/
def undecided (s : ℝ) (q : ℕ) : Prop := -width q < s ∧ s < width q

lemma width_pos {q : ℕ} (hq : 0 < q) : 0 < width q :=
  one_div_pos.mpr (Nat.cast_pos.mpr hq)

lemma width_le {q r : ℕ} (hq : 0 < q) (hr : q ≤ r) : width r ≤ width q :=
  one_div_le_one_div_of_le (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr hr)

/-- A drop by more than twice the tolerance at the left endpoint. -/
def drops (I : Set ℕ) (s w : ℕ → ℝ) : Prop :=
  ∀ i, i ∈ I → i+1 ∈ I → s (i+1) + 2 * w i < s i

/-- All steps after the first preserve the gain of the first step. -/
lemma drop_between {I : Set ℕ} {s w : ℕ → ℝ} (interval : I.OrdConnected)
    (step : drops I s w) (pos : ∀ k ∈ I, 0 ≤ w k)
    {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hij : i < j) :
    s j + 2 * w i < s i := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst j
      exact step i hi hj
    have mem : j ∈ I := interval.out hi hj ⟨by omega, by omega⟩
    have first := ih mem (by omega)
    have next := step j mem hj
    linarith [pos j mem]

/-- With d fixed there cannot be two exceptional integer palettes. -/
theorem palette_unique {I : Set ℕ} {s : ℕ → ℝ} (interval : I.OrdConnected)
    (positive : ∀ q ∈ I, 0 < q) (step : drops I s width)
    {q r : ℕ} (hq : q ∈ I) (hr : r ∈ I)
    (x : undecided (s q) q) (y : undecided (s r) r) : q = r := by
  have pos (k) (hk : k ∈ I) := (width_pos (positive k hk)).le
  rcases lt_trichotomy q r with h|h|h
  · have a := drop_between interval step pos hq hr h
    linarith [width_le (positive q hq) h.le, x.2, y.1]
  · exact h
  · have a := drop_between interval step pos hr hq h
    linarith [width_le (positive r hr) h.le, x.1, y.2]

/-- With q fixed there cannot be two exceptional integer degrees. -/
theorem degree_unique {I : Set ℕ} {s : ℕ → ℝ} {q : ℕ}
    (interval : I.OrdConnected) (hq : 0 < q)
    (step : ∀ d, d ∈ I → d+1 ∈ I → s d + 2 * width q < s (d+1))
    {d e : ℕ} (hd : d ∈ I) (he : e ∈ I)
    (x : undecided (s d) q) (y : undecided (s e) q) : d = e := by
  have down : drops I (fun k => -s k) (fun _ => width q) := by
    intro k hk hk'
    linarith [step k hk hk']
  have pos : ∀ k ∈ I, 0 ≤ width q := fun _ _ => (width_pos hq).le
  rcases lt_trichotomy d e with h|h|h
  · have a := drop_between interval down pos hd he h
    linarith [x.1, y.2]
  · exact h
  · have a := drop_between interval down pos he hd h
    linarith [x.2, y.1]

/-- The exceptional degrees inject into the candidate palettes.
This only requires vertical spacing, with no horizontal spacing assumption. -/
theorem exception_count (D Q : Finset ℕ) (band : ℕ → Set ℕ) (s : ℕ → ℕ → ℝ)
    (positive : ∀ q ∈ Q, 0 < q)
    (interval : ∀ q ∈ Q, (band q).OrdConnected)
    (step : ∀ q ∈ Q, ∀ d, d ∈ band q → d+1 ∈ band q →
      s d q + 2 * width q < s (d+1) q)
    (exception : ∀ d ∈ D, ∃ q ∈ Q, d ∈ band q ∧ undecided (s d q) q) :
    D.card ≤ Q.card := by
  choose! f hf hm hx using exception
  refine Finset.card_le_card_of_injOn f (fun d hd => hf d hd) ?_
  intro d hd e he eq
  have memE := hm e he
  have exE := hx e he
  rw [← eq] at memE exE
  exact degree_unique (s := fun i => s i (f d))
    (interval _ (hf d hd)) (positive _ (hf d hd)) (step _ (hf d hd))
    (hm d hd) memE (hx d hd) exE

/-- An explicit bracket [a+1,b] for the possible threshold.
The left and right score tests are exact initial and final segments. -/
theorem integer_bracket {lo hi : ℕ} {s : ℕ → ℝ}
    (posLo : 0 < lo) (ord : lo ≤ hi)
    (left : width lo ≤ s lo) (right : s hi ≤ -width hi)
    (step : drops (Set.Icc lo hi) s width) :
    ∃ a b : ℕ, lo ≤ a ∧ b ≤ hi ∧ (b = a + 1 ∨ b = a + 2) ∧
      ∀ q ∈ Set.Icc lo hi, (q ≤ a ↔ width q ≤ s q) ∧
        (b ≤ q ↔ s q ≤ -width q) := by
  classical
  let I := Set.Icc lo hi
  have positive (q) (hq : q ∈ I) : 0 < q := lt_of_lt_of_le posLo hq.1
  have pos (q) (hq : q ∈ I) := (width_pos (positive q hq)).le
  let A := (Finset.Icc lo hi).filter (fun q => width q ≤ s q)
  let B := (Finset.Icc lo hi).filter (fun q => s q ≤ -width q)
  have neA : A.Nonempty :=
    ⟨lo, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ord⟩, left⟩⟩
  have neB : B.Nonempty :=
    ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ord, le_rfl⟩, right⟩⟩
  let a := A.max' neA
  let b := B.min' neB
  have ha : a ∈ I ∧ width a ≤ s a :=
    let h := Finset.mem_filter.mp (A.max'_mem neA)
    ⟨Finset.mem_Icc.mp h.1, h.2⟩
  have hb : b ∈ I ∧ s b ≤ -width b :=
    let h := Finset.mem_filter.mp (B.min'_mem neB)
    ⟨Finset.mem_Icc.mp h.1, h.2⟩
  have classify : ∀ q ∈ I, (q ≤ a ↔ width q ≤ s q) ∧ (b ≤ q ↔ s q ≤ -width q) := by
    intro q hq
    constructor
    · constructor
      · intro h
        rcases eq_or_lt_of_le h with e|lt
        · exact e.symm ▸ ha.2
        · have bound := drop_between Set.ordConnected_Icc step pos hq ha.1 lt
          linarith [ha.2, pos _ ha.1, pos q hq]
      · intro yes
        exact A.le_max' q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hq, yes⟩)
    · constructor
      · intro h
        rcases eq_or_lt_of_le h with e|lt
        · exact e ▸ hb.2
        · have bound := drop_between Set.ordConnected_Icc step pos hb.1 hq lt
          linarith [hb.2, pos _ hb.1, width_le (positive _ hb.1) lt.le]
      · intro yes
        exact B.min'_le q (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hq, yes⟩)
  have ab : a < b := by
    by_contra! h
    have plus := (classify b hb.1).1.mp h
    linarith [hb.2, width_pos (positive _ hb.1)]
  have between (q : ℕ) (aq : a < q) (qb : q < b) : q ∈ I ∧ undecided (s q) q := by
    have mem : q ∈ I := ⟨le_trans ha.1.1 aq.le, le_trans qb.le hb.1.2⟩
    obtain ⟨low, high⟩ := classify q mem
    exact ⟨mem, lt_of_not_ge (fun h => qb.not_ge (high.mpr h)),
      lt_of_not_ge (fun h => aq.not_ge (low.mpr h))⟩
  refine ⟨a, b, ha.1.1, hb.1.2, ?_, classify⟩
  by_contra h
  obtain ⟨m, x⟩ := between (a+1) (by omega) (by omega)
  obtain ⟨n, y⟩ := between (a+2) (by omega) (by omega)
  have impossible := palette_unique Set.ordConnected_Icc positive step m n x y
  omega

/-- Connectivity on feasible palettes is monotone if the two known segments
are separated by at most one integer. No assertion on mixing at the undecided
integer enters this implication. -/
theorem connectivity_threshold {a b : ℕ} (gap : b = a + 1 ∨ b = a + 2)
    (feasible connected : ℕ → Prop)
    (bad : ∀ q, feasible q → q ≤ a → ¬connected q)
    (good : ∀ q, feasible q → b ≤ q → connected q)
    (existsAt : ∀ q, a < q → feasible q) :
    ∃ k : ℕ, (k = a + 1 ∨ k = b) ∧ feasible k ∧ connected k ∧
      ∀ q, feasible q → (connected q ↔ k ≤ q) := by
  by_cases atNext : connected (a+1)
  · refine ⟨a+1, Or.inl rfl, existsAt _ (by omega), atNext, ?_⟩
    intro q hq
    constructor
    · intro c
      exact Nat.succ_le_of_lt (lt_of_not_ge (fun le => bad q hq le c))
    · intro le
      by_cases he : q = a+1
      · exact he.symm ▸ atNext
      · exact good q hq (by omega)
  · have hb := existsAt b (by omega)
    refine ⟨b, Or.inr rfl, hb, good b hb le_rfl, ?_⟩
    intro q hq
    refine ⟨?_, good q hq⟩
    intro c
    have qa : ¬q ≤ a := fun le => bad q hq le c
    have qn : q ≠ a+1 := fun e => atNext (e ▸ c)
    omega

end PaperB.Score
