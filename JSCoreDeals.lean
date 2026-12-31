module
public import JSCoreWeight

@[expose] public section

/-! Convert the endpoint-word bounds back to random deals, before exposing a single match. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSCore
open Real Finset SlotsBF50
set_option maxHeartbeats 410000

variable {q n m d : ℕ} {a : ℝ}

def classes (f : Fin n → Fin q) := ModeBE50.empirical (HistBE50.freq f) (Fintype.card (Fin n))

def full (a : ℝ) (p : Fin q → ℝ) (w : Slots m → Fin q) :=
  ∀ i j, i ≠ j → ↑m * cap a (max (p i) (p j)) q ≤ hits i j w

def routine (a : ℝ) (f : Fin n → Fin q) (e : Deals (Fin n) d m) : Prop :=
  balanced a (classes f) ∧ full a (classes f) (f ∘ source e)

def charge (q m : ℕ) (a : ℝ) := exp (budget (Fin q) m) * (base q a)^m

lemma charge_nn (hq : 2 ≤ q) (m : ℕ) (a : ℝ) : 0 ≤ charge q m a := by
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have he : 0 ≤ 1-1/(q:ℝ) := sub_nonneg.mpr (div_le_self (by norm_num) h)
  unfold charge base
  positivity

lemma transfer {V I : Type} [Fintype V] [Fintype I]
    (h : Fintype.card V*d = 2*m) (hm : 0 < m) (f : V → I) (P : (Slots m → I) → Prop) :
    prob (fun e : Deals V d m => P (f ∘ source e)) ≤
    exp (budget I m) * ∑ w with P w, DrawO50.weight
      (ModeBE50.empirical (HistBE50.freq f) (Fintype.card V)) w := by
  have hd : 0 < d := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h; omega
  have he := SampleBE50.upper (f ∘ Prod.fst) P
    (Fintype.equivOfCardEq (SlotsBF50.size h)) (by rw [slots]; omega)
  have hr : ModeBE50.empirical (HistBE50.freq (f ∘ (Prod.fst : V × Fin d → V)))
      (Fintype.card (Slots m)) = ModeBE50.empirical (HistBE50.freq f) (Fintype.card V) := by
    funext z
    rw [HistBE50.stubs,slots,← h,ModeBE50.empirical,ModeBE50.empirical,Nat.cast_mul,Nat.cast_mul]
    exact mul_div_mul_right _ _ (by positivity)
  have ev : (univ : Finset (Deals V d m)).filter (fun e => P (f ∘ source e)) =
      ProjectBE50.hits (Slots m) (f ∘ (Prod.fst : V × Fin d → V)) P := by
    ext e
    simp only [ProjectBE50.hits,mem_filter,mem_univ,true_and]
    exact Iff.rfl
  rw [hr,slots] at he
  rw [prob,SlotsBF50.count h,ev]
  refine he.trans_eq (congrArg (exp (budget I m) * ·) ?_)
  refine sum_congr (by ext; simp) fun _ _ => rfl

lemma sparse_deal (h : n*d = 2*m) (hm : 0 < m) (hq : 2 ≤ q) (ha : 0 ≤ a) (hu : a ≤ 1)
    (f : Fin n → Fin q) (hb : balanced a (classes f)) {i j : Fin q} (hij : i ≠ j) :
    prob (fun e : Deals (Fin n) d m => sparse a (classes f) i j (f ∘ source e)) ≤
      charge q m a := by
  have hd : 0 < d := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h; omega
  have hn : 0 < n := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h; omega
  have h' : Fintype.card (Fin n)*d = 2*m := by simpa using h
  have hp : DrawO50.Law (classes f) := ModeBE50.law (HistBE50.total f) (by simpa using hn)
  exact (transfer h' hm f (sparse a (classes f) i j)).trans
    (mul_le_mul_of_nonneg_left (sparse_weight hp hq ha hu hb hij) (exp_pos _).le)

lemma union_deals {I : Type} [Fintype I] {Q : Deals (Fin n) d m → Prop}
    (F : I → Deals (Fin n) d m → Prop) (h : ∀ e, Q e → ∃ i, F i e) :
    prob Q ≤ ∑ i, prob (F i) := by
  let E := fun i => univ.filter (F i)
  have he : univ.filter Q ⊆ univ.biUnion E := by
    intro e he
    obtain ⟨i,hi⟩ := h e (mem_filter.mp he).2
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hu := (card_le_card he).trans card_biUnion_le
  simp_rw [prob_cast145]
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr hu

theorem excluded (h : n*d = 2*m) (hm : 0 < m) (hq : 2 ≤ q) (ha : 0 ≤ a) (hu : a ≤ 1)
    (f : Fin n → Fin q) :
    prob (fun e : Deals (Fin n) d m => succeeds (· ≠ ·) f e ∧ ¬routine a f e) ≤
      (q:ℝ)^2 * charge q m a := by
  have hn : 0 < n := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h; omega
  have h' : Fintype.card (Fin n)*d = 2*m := by simpa using h
  have hp : DrawO50.Law (classes f) := ModeBE50.law (HistBE50.total f) (by simpa using hn)
  by_cases hb : balanced a (classes f)
  · let F := fun z : Fin q × Fin q => fun e : Deals (Fin n) d m =>
      z.1 ≠ z.2 ∧ sparse a (classes f) z.1 z.2 (f ∘ source e)
    refine le_trans (union_deals F ?_) ?_
    · rintro e ⟨he,hg⟩
      have hf : ¬full a (classes f) (f ∘ source e) := fun hx => hg ⟨hb,hx⟩
      unfold full at hf
      push Not at hf
      obtain ⟨i,j,hij,hk⟩ := hf
      exact ⟨(i,j),hij,he,hk.le⟩
    refine le_trans (sum_le_sum (g:=fun _ => charge q m a) ?_) ?_
    · rintro ⟨i,j⟩ _
      by_cases hij : i = j
      · subst j
        simpa [prob,F] using charge_nn hq m a
      exact (deals_mono145 (fun _ he => he.2)).trans (sparse_deal h hm hq ha hu f hb hij)
    simp [Fintype.card_prod,sq]
  have hs : (1:ℝ) ≤ (q:ℝ)^2 := by
    have : (2:ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  refine le_trans ?_ (le_mul_of_one_le_left (charge_nn hq m a) hs)
  refine (deals_mono145 (fun _ he => he.1)).trans
    ((MatchBF50.upper (· ≠ ·) f h' hm).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (distinct148 hp (by omega)).1
    (uneven hp hq ha hb) _) (exp_pos _).le

end PaperB.Overlap107.JSCore
#print axioms PaperB.Overlap107.JSCore.excluded
