module
public import Usage50

@[expose] public section

/-! A cut estimate at a single threshold. We only use its
consequence for the long-list probabilities on the free sites. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44
open AtomBudget50 RootFlow50 Long50 Usage50 Burden50
namespace Column50
set_option maxHeartbeats 2100000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x v y : V} {ℓ K R : ℝ}

def Cut (A : Network V) (q : ℕ) (R ℓ : ℝ) :=
  ∀ p : V → ℝ, (∀ y, 0 ≤ p y ∧ p y ≤ R / ℓ) →
    9 * log ℓ * Fintype.card V ≤ exp ℓ * ∑ y, p y →
    100000 * (cap R)^2 * q * mass (low A ℓ p) ≤ ℓ * Fintype.card V

def Induced (G A : Network V) := (∀ v, G.nb v ⊆ A.nb v) ∧
  ∀ y, (G.nb y).Nonempty → ∀ v ∈ A.nb y, (G.nb v).Nonempty → v ∈ G.nb y

omit [Fintype V] in
lemma induced (A : Network V) (W : Finset V) : Induced (Free45.cut A W) A := by
  refine ⟨fun _ _ hy => ((Free45.mem_cut A).mp hy).2.2,?_⟩
  intro y hy v hv h
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := h
  exact (Free45.mem_cut A).mpr ⟨((Free45.mem_cut A).mp ha).1,((Free45.mem_cut A).mp hb).1,hv⟩

def Usage (R ℓ : ℝ) (s : LState G L) :=
  ∀ i, 9 * log ℓ * Fintype.card V ≤ exp ℓ * ∑ y, z R ℓ s i y

def Budget (R ℓ : ℝ) (s : LState G L) :=
  ℓ^6 * mass (small R ℓ s) ≤ Fintype.card V ∧ Usage R ℓ s

def misses (A : Network V) (R ℓ : ℝ) (s : LState G L) (y : V) :=
  ∑ i, ind (low A ℓ (z R ℓ s i) y)

lemma row (h : Induced G A) (s : LState G L) (hy : (G.nb y).Nonempty)
    (i : C) (R ℓ : ℝ) : (∑ v ∈ G.nb y, z R ℓ s i v) = ∑ v ∈ A.nb y, z R ℓ s i v := by
  refine sum_subset (h.1 y) ?_
  intro v hv he
  exact ite_eq_right (fun h' => he (h.2 y hy v hv h'.1))

lemma misses_nn (A : Network V) (R ℓ : ℝ) (s : LState G L) (y : V) :
    0 ≤ misses A R ℓ s y := sum_nonneg fun _ _ => ind_nonneg _

lemma total (hR : 1 ≤ R) (hl : 0 < ℓ) (s : LState G L)
    (hs : Usage R ℓ s) (hc : Cut A (Fintype.card C) R ℓ) :
    100000 * (cap R)^2 * (∑ y, misses A R ℓ s y) ≤ ℓ * Fintype.card V := by
  by_cases hq : Fintype.card C = 0
  · have hn := Fintype.card_eq_zero_iff.mp hq
    simp only [misses,sum_of_isEmpty,sum_const_zero,mul_zero]
    positivity
  have hp : 0 < (Fintype.card C : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
  have h := sum_le_sum (s:=univ) fun i _ =>
    hc (z R ℓ s i) (fun y => ⟨(bounds _ _ _ _ _).1,capped hR hl s i y⟩) (hs i)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  unfold misses
  rw [sum_comm]
  apply le_of_mul_le_mul_left _ hp
  unfold mass at h
  linarith only [h]

def estimate (A : Network V) (R ℓ : ℝ) (s : LState G L) (y : V) :=
  3*ℓ * ind (many R ℓ s y) + 1/ℓ^2 + (cap R/ℓ)^2 * misses A R ℓ s y

lemma estimate_nn (hl : 0 ≤ ℓ) (A : Network V) (R : ℝ) (s : LState G L) (y : V) :
    0 ≤ estimate A R ℓ s y := add_nonneg
  (add_nonneg (mul_nonneg (by positivity) (ind_nonneg _)) (by positivity))
  (mul_nonneg (sq_nonneg _) (misses_nn _ _ _ _ _))

theorem local_bound (H : Frame G L ℓ K) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (h : Induced G A) (s : LState G L) (hy : y ∈ Shape45.I G v v x) :
    price ℓ (output s y v) ≤ estimate A R ℓ s y := by
  have hl : 1 ≤ ℓ := by linarith [H.min]
  have hp := H.pos
  unfold estimate
  by_cases hm : many R ℓ s y
  · rw [ind_pos hm,mul_one]
    exact ((upper hl _).trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (misses_nn _ _ _ _ _)))
  have hb := Long50.atom H hR hc s hy hm
  have he : ∀ i, (output s y v).p i ≤ 1/2 := fun i => (hb i).trans
    ((div_le_div_iff₀ hp (by norm_num)).mpr (by linarith))
  rw [ind_neg hm,mul_zero,zero_add,no_heavy _ he]
  let p := (output s y v).p
  have ht : ∑ i, p i = 1 := (output s y v).total
  have hsum : 1/ℓ^2 = ∑ i, (1/ℓ^2) * p i := by rw [← mul_sum,ht,mul_one]
  rw [hsum,misses,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hn : 0 ≤ p i := (output s y v).pos i
  by_cases ht' : low A ℓ (z R ℓ s i) y
  · rw [ind_pos ht',mul_one]
    exact (pow_le_pow_left₀ hn (hb i) 2).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) hn))
  rw [ind_neg ht',mul_zero,add_zero,sq (p i)]
  have hu : ¬low G ℓ (z R ℓ s i) y := by
    unfold low
    rwa [row h s ⟨v,(G.sym _ _).mp (Shape45.I_mem G hy)⟩ i R ℓ]
  exact mul_le_mul_of_nonneg_right (Usage50.atom H.min s hy i hu) hn

end Column50
#print axioms Column50.induced
#print axioms Column50.total
#print axioms Column50.local_bound
