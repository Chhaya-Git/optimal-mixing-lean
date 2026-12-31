module
public import MarginS50

@[expose] public section

/-! The observed number of very short users is small simultaneously
for all colours, except on a controlled fraction of the move energy. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open Draw44 (expect)
namespace SelectS50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P : ℝ}

open RowS50 SparseS50 GateS50 MarginS50

def few (R ℓ : ℝ) (s : LState G L) :=
  ∀ i, mass (shortUser R ℓ s i) ≤ beta V ℓ

def coarse (P ℓ : ℝ) (s : LState G L) := mass (small P ℓ s) ≤ tau V ℓ

def exception (P R ℓ : ℝ) (s : LState G L) := coarse P ℓ s ∧ ¬few R ℓ s

def weight (P R ℓ : ℝ) (s : LState G L) (i : C) :=
  gate (beta V ℓ) (tau V ℓ) (mass (shortUser R ℓ s i)) (mass (small P ℓ s))

lemma unit (R ℓ : ℝ) (v : V) (s : LState G L) : ∑ i, ind (shortUser R ℓ s i v) ≤ 1 := by
  rw [sum_eq_single (s.1.val v)]
  · exact (Copy50.indicator _ _).2
  · intro i _ h; exact ind_neg (fun e => h e.2.symm)
  · simp

lemma cost (H : Frame G L ℓ K) (F : LState G L → ℝ) (x : V) :
    (∑ v, condVar (Q G L x v) F) ≤ exp ℓ * CostU50.cost x F := by
  let f y := condVar (experiment L {y} 0) F
  have hf : ∀ y, 0 ≤ f y := fun _ => CostU50.nn _ _
  calc
    _ ≤ ∑ v, ∑ y ∈ univ.erase x, if v ∈ G.nb y then f y else 0 := by
      refine sum_le_sum fun v _ =>
        (Product48.both L 0 F _ (Shape45.S_indep G v v x)).2.trans ?_
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hf y)
      intro y hy
      have hs : y ≠ x := by
        unfold Shape45.S at hy
        simp only [mem_filter] at hy
        exact hy.2.2.1
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hs,mem_univ _⟩,
        (G.sym _ _).mp (Shape45.S_sub G v v x hy)⟩
    _ ≤ _ := by
      rw [sum_comm,CostU50.cost,mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [Fintype.sum_ite_mem (G.nb y) (fun _ => f y),sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (H.deg y) (hf _)

theorem bound (H : Frame G L ℓ K) (hP : 1 ≤ P) (hpr : P ≤ R) (hr : cap P ≤ R)
    (hc : 2 * cap R ≤ ℓ) (h : Column50.Induced G A)
    (hb : Centred45.residual A (exp ℓ)) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hi : Classes A ℓ) (x : V) (F : LState G L → ℝ) :
    beta V ℓ * part F (exception P R ℓ) ≤
      beta V ℓ/512 * normSq F + 4 * exp ℓ * CostU50.cost x F := by
  obtain ⟨ha,ha',he⟩ := values H.min hn
  let D v := lab (G:=G) L (Shape45.S G v v x) 0
  let Y (i : C) v (s : LState G L) := ind (shortUser R ℓ s i v)
  have he' : 0 ≤ error V ℓ := by unfold error; positivity
  refine (ContractS50.bound D (weight P R ℓ) Y (unit R ℓ) (fun _ _ _ => ind_nonneg _)
    (fun _ _ => GateS50.unit ha _ _ _) ?_ ?_ he' _ ?_ F).trans ?_
  · intro v s t ht i
    have hu := LocalS50.support (x:=x) (y:=v) ht
    exact stable ha (sq_nonneg _) (LocalS50.fine H R hu i) (LocalS50.coarse H P hu)
  · intro s i hp
    obtain ⟨hm,ht⟩ := active ha hp
    refine (PredictS50.all H hP hpr hr hc h hb hn hi s i x ht.le).trans ?_
    change _ ≤ mass (shortUser R ℓ s i) / 4
    linarith only [hm]
  · intro s hs
    obtain ⟨ht,hh⟩ := hs
    rw [few,not_forall] at hh
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,GateS50.one ha ha' (le_of_not_ge hi) ht,le_of_not_ge hi⟩
  change 4 * (_ + ∑ v, condVar (Q G L x v) F) ≤ _
  linarith only [mul_le_mul_of_nonneg_right he (normSq_nn F),cost H F x]

end SelectS50
#print axioms SelectS50.cost
#print axioms SelectS50.bound
