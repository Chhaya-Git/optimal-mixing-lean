module
public import ExpandX50

@[expose] public section

/-! For cuts having one side of size at most n/d, an arbitrary positive
multiple of log d suffices when the degree is large enough. -/
noncomputable section
open scoped Classical
namespace PaperB.Clear97
open Finset Real EnsembleY50 ScopeH50 CutsC50 GraphY50 EdgesT50
open StepX50 ExpandX50 MultiplicityP50

variable {V : Type*} [Fintype V] {d : ℕ} {ℓ c M : ℝ} {A B : Finset V}

private def weight (M : ℝ) (A B : Finset V) (e : V × V) :=
  exp (M*mult A B e)-1

omit [Fintype V] in
private theorem weight_nonneg (hM : 0 ≤ M) (A B : Finset V) (e : V × V) :
    0 ≤ weight M A B e :=
  sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg hM (MultiplicityP50.range A B e).1))

omit [Fintype V] in
/-- A directed count uses an undirected edge at most twice, even when
the two sides of the cut overlap. -/
private theorem weight_price (hM : 0 ≤ M) (A B : Finset V) (e : V × V) :
    weight M A B e ≤ exp (2*M)*mult A B e := by
  have h : mult A B e = 0 ∨ 1 ≤ mult A B e := by
    unfold mult arrow Rare44.ind
    split_ifs <;> norm_num
  rcases h with h|h
  · simp [weight,h]
  refine (sub_le_self _ zero_le_one).trans ?_
  apply le_trans _ (le_mul_of_one_le_right (exp_pos _).le h)
  rw [exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonneg_right (MultiplicityP50.range A B e).2 hM

private theorem weight_sum (hM : 0 ≤ M) (A B : Finset V) :
    ∑ e ∈ keys (A ∪ B), weight M A B e ≤ exp (2*M)*((A.card:ℝ)*B.card) := by
  refine (sum_le_sum fun e _ => weight_price hM A B e).trans ?_
  rw [← Finset.mul_sum,MultiplicityP50.total (EdgesT50.subset _),edges]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have h : ∀ y : V, CutsC50.count (graphOf (keys (A ∪ B))) A y ≤ A.card :=
    fun _ => Nat.cast_le.mpr (card_le_card inter_subset_right)
  exact (sum_le_sum fun y _ => h y).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

private theorem weight_moment (G : Network V) (A B : Finset V) (M : ℝ) :
    tilt (keys (A ∪ B)) (weight M A B) G = exp (M*edges G A B) := by
  have he : ∑ e ∈ keys (A ∪ B) ∩ encode G, mult A B e = edges G A B := by
    rw [sum_subset inter_subset_right (fun e he hn => MultiplicityP50.inside A B
      (encode_sub G he) (fun h => hn (mem_inter.mpr ⟨h,he⟩))),
      MultiplicityP50.total (encode_sub G),decode]
  simp only [tilt,weight,show ∀ a : ℝ, 1+(a-1) = a by intro a; ring,
    ← exp_sum,← Finset.mul_sum,he]

theorem tilted_cut98 (H : Data (Fintype.card V) d ℓ) (hM : 0 ≤ M)
    (hs : 64*(A.card+B.card) ≤ Fintype.card V) (u : ℝ) :
    uniform d (fun G : Network V => u < edges G A B)*exp (M*u) ≤
      exp (density (Fintype.card V) d * (exp (2*M)*((A.card:ℝ)*B.card))) := by
  have h := Nat.mul_le_mul_left 64 (card_union_le A B)
  have he := transform H (h.trans hs) (weight_nonneg hM A B)
  refine le_trans ?_ (he.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (weight_sum hM A B) (by unfold density; positivity))))
  rw [uniform,div_mul_eq_mul_div,← nsmul_eq_mul,← sum_const]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun g _ _ => by rw [weight_moment]; exact (exp_pos _).le))
  intro G hg
  rw [weight_moment]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hg).2.le hM)

theorem cut98 (H : Data (Fintype.card V) d ℓ) (hc : 0 < c) (he : exp (128/c) ≤ ℓ)
    (A B : Finset V) (ha : (A.card:ℝ) ≤ Fintype.card V / (d:ℝ))
    (hs : 64*(A.card+B.card) ≤ Fintype.card V) :
    uniform d (fun G : Network V => c*ℓ*((A.card:ℝ)+B.card) < edges G A B) ≤
      exp (-32*ℓ*((A.card:ℝ)+B.card)) := by
  have hn := H.hn
  have hℓ := H.hℓ
  have hw : density (Fintype.card V) d * (A.card:ℝ) ≤ 2 := by
    rw [density,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ H.hd).mp ha,hn]
  apply le_of_mul_le_mul_right _ (exp_pos ((64/c)*(c*ℓ*((A.card:ℝ)+B.card))))
  refine (tilted_cut98 H (by positivity : 0 ≤ 64/c) hs _).trans ?_
  rw [← exp_add,exp_le_exp,show 2*(64/c) = 128/c by ring,
    show 64/c*(c*ℓ*((A.card:ℝ)+B.card)) = 64*ℓ*((A.card:ℝ)+B.card) by field_simp]
  have h₁ := mul_le_mul hw he (exp_pos _).le (by norm_num : (0:ℝ) ≤ 2)
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) B.card),
    mul_nonneg hℓ.le (Nat.cast_nonneg (α:=ℝ) A.card),
    mul_nonneg hℓ.le (Nat.cast_nonneg (α:=ℝ) B.card)]

end PaperB.Clear97
#print axioms PaperB.Clear97.tilted_cut98
#print axioms PaperB.Clear97.cut98
