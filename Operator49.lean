module
public import Matrix49

@[expose] public section

/-! The restored multiplier, followed by a radius-six sum, has a
state-independent Euclidean operator bound. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Series48 Resolve45 Independent44 Frame45 Spectral45
open Near48 (ball W)
namespace Operator49
set_option maxHeartbeats 1800000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {ℓ K : ℝ}

def drow (ℓ : ℝ) := (8 / (Size45.D ℓ:ℝ)) * exp ℓ

def wrow (ℓ : ℝ) (r : ℕ) :=
  (∑ i ∈ range (2*r+2), drow ℓ ^ i) + (1 + exp ℓ)^r * (2 * Rate48.rho ℓ ^ (2*r+2))

def budget (ℓ : ℝ) := wrow ℓ 12 * (drow ℓ * ((2 * Rate48.rho ℓ^13) *
  (drow ℓ * wrow ℓ 12))) * (1 + exp ℓ)^6

lemma dnn (ℓ : ℝ) : 0 ≤ drow ℓ := by unfold drow; positivity
lemma wnn (ℓ : ℝ) (r : ℕ) : 0 ≤ wrow ℓ r := by
  have := dnn ℓ
  have := Rate48.nn ℓ
  unfold wrow
  positivity
lemma bnn (ℓ : ℝ) : 0 ≤ budget ℓ := by
  have := dnn ℓ
  have := Rate48.nn ℓ
  have := wnn ℓ 12
  unfold budget
  positivity

def masked (G : Network V) (r : ℕ) (M : V → V → ℝ) (x z : V) :=
  if z ∈ ball G r x then M x z else 0

def incidence (G : Network V) (r : ℕ) := masked G r (fun _ _ => 1)

lemma mask_sum (G : Network V) (r : ℕ) (M : V → V → ℝ) (x : V) (f : V → ℝ) :
    ∑ z, masked G r M x z * f z = ∑ z ∈ ball G r x, M x z * f z := by
  simp only [masked, ite_mul, zero_mul, Fintype.sum_ite_mem]

lemma schur_mask {M : V → V → ℝ} {r : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hnn : ∀ x z, 0 ≤ M x z) (hs : ∀ x z, M x z = M z x)
    (hr : ∀ x, ∑ z ∈ ball G r x, M x z ≤ a) :
    contraction (masked G r M) a := by
  have sym (x z : V) : masked G r M x z = masked G r M z x := by
    have eq : z ∈ ball G r x ↔ x ∈ ball G r z := by
      simp only [ball, mem_filter, mem_univ, true_and]
      exact ⟨Bridge48.reverse, Bridge48.reverse⟩
    simp only [masked, eq, hs x z]
  have row (x : V) : ∑ z, masked G r M x z ≤ a := by
    simpa only [masked, Fintype.sum_ite_mem] using hr x
  refine Matrix49.schur (fun x z => ?_) ha row (fun z => ?_)
  · unfold masked; split_ifs; exact hnn _ _; exact le_rfl
  · exact (sum_congr rfl fun x _ => sym x z).trans_le (row _)

omit [Fintype V] in
lemma dsym (G : Network V) (ℓ : ℝ) (x y : V) : Near48.D G ℓ x y = Near48.D G ℓ y x := by
  simp only [Near48.D, G.sym x y]

variable (hd : ∀ y, ((G.nb y).card : ℝ) ≤ exp ℓ)
include hd

lemma incidence_norm (r : ℕ) : contraction (incidence G r) ((1 + exp ℓ)^r) := by
  refine schur_mask (by positivity) (by intros; norm_num) (fun x y => rfl) (fun x => ?_)
  simpa [ball] using Volume45.ball_card _ hd x r

lemma dnorm : contraction (Near48.D G ℓ) (drow ℓ) :=
  Matrix49.schur (Near48.entry_nn G ℓ) (dnn ℓ) (Near48.entry_row G ℓ hd)
    (fun z => (sum_congr rfl fun x _ => dsym G ℓ x z).trans_le (Near48.entry_row G ℓ hd z))

lemma wnorm (r m : ℕ) (hm : m ≤ r) : contraction (masked G m (W G ℓ r)) (wrow ℓ r) := by
  refine schur_mask (wnn ℓ r) (Near48.nn G ℓ r) (fun x z => ?_) (fun x => ?_)
  · unfold W
    rw [Matrix49.front_sym (dsym G ℓ) _ x z]
  · refine (sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => Near48.nn G ℓ r x z)).trans
      (Near48.row G ℓ hd r x)
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _, Locality45.mono hm (mem_filter.mp hz).2⟩

omit hd in
lemma factor (G : Network V) (D W M Z : V → V → ℝ) (hw : ∀ x z, W x z = W z x) :
    Far48.weight G D W M Z =
      Matrix49.prod (masked G 6 W) (Matrix49.prod D (Matrix49.prod (tail M Z 13)
        (Matrix49.prod D (masked G 12 W)))) := by
  funext x z
  rw [Matrix49.prod, mask_sum]
  refine sum_congr rfl fun i _ => congrArg (W x i * ·) ?_
  unfold Matrix49.prod
  refine sum_congr rfl fun u _ => congrArg (D i u * ·) (sum_congr rfl fun v _ =>
    congrArg (tail M Z 13 u v * ·) ?_)
  have sym (j : V) : masked G 12 W j z = masked G 12 W z j := by
    have e : z ∈ ball G 12 j ↔ j ∈ ball G 12 z := by
      simp only [ball, mem_filter, mem_univ, true_and]
      exact ⟨Bridge48.reverse, Bridge48.reverse⟩
    simp only [masked, e, hw j z]
  conv_rhs => arg 2; ext j; rw [sym j]
  simp only [masked, mul_ite, mul_zero, Fintype.sum_ite_mem]

omit hd

variable (H : Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
  (hb : bilinear G (exp ℓ)) (he : expansion G (exp ℓ))
include hn hb he

theorem norm (s : LState G L) :
    contraction (Matrix49.prod (Restore49.weight H s) (incidence G 6)) (budget ℓ) := by
  apply Matrix49.compose _ (incidence_norm H.deg 6)
  by_cases hs : Restore49.good ℓ s
  · have eq : Restore49.weight H s = Witness48.weight H s := by
      funext x z; exact ite_eq_left hs
    rw [eq]
    unfold Witness48.weight
    have sym (x z : V) : W G ℓ 12 x z = W G ℓ 12 z x :=
      congrArg (· + 2 * Rate48.rho ℓ ^ (2*12+2))
        (Matrix49.front_sym (dsym G ℓ) (2*12+2) x z)
    rw [factor G _ _ _ _ sym]
    have hz := (solve H s).choose_spec.2 (Stationary45.safe H hn hb he s hs)
    exact Matrix49.compose (wnorm H.deg 12 6 (by decide))
      (Matrix49.compose (dnorm H.deg)
        (Matrix49.compose (Matrix49.tail_bound hz (Rate48.nn ℓ) (Rate48.half H.min hn)
          (Restore49.contract H hn hb s hs) 13)
          (Matrix49.compose (dnorm H.deg) (wnorm H.deg 12 12 le_rfl))))
  · intro f
    simp only [Restore49.weight, hs, ite_false, zero_mul, sum_const_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

theorem quadratic (s : LState G L) (h : V → ℝ) :
    (∑ x, h x * ∑ z, Restore49.weight H s x z * ∑ y ∈ ball G 6 z, h y) ≤
      budget ℓ * ∑ x, h x ^ 2 := by
  have hh := Matrix49.quadratic (bnn ℓ) (norm H hn hb he s) h
  simp only [Matrix49.transform, incidence, mask_sum, one_mul] at hh
  exact hh

end Operator49
#print axioms Operator49.norm
#print axioms Operator49.quadratic
