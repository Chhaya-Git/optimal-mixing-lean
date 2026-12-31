module
public import Cov134

@[expose] public section

/-! Directed occupancies indexed by the two orientations of each allowed pair. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Matrix Finset Real
set_option maxHeartbeats 1700000
variable {C : Type} [Fintype C] {d : ℕ} {N : C → Finset C}

def edge134 (N : C → Finset C) (b : reps118 N ⊕ reps118 N) : C × C :=
  Sum.elim (fun i => i.val) (fun i => i.val.swap) b

theorem edge_injective134 (N : C → Finset C) : Function.Injective (edge134 N) := by
  let f : reps118 N ⊕ reps118 N → reps118 N × Bool :=
    Sum.elim (fun i => (i,false)) (fun i => (i,true))
  have hf (x) : edge134 N x = label118 N (f x) := by cases x <;> rfl
  intro x y h
  rw [hf,hf] at h
  have e := (label118 N).injective h
  cases x <;> cases y <;> simp_all only [f, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
    Bool.false_eq_true, Bool.true_eq_false, and_false, and_true]

theorem edge_allowed134 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j)
    (b : reps118 N ⊕ reps118 N) : (edge134 N b).2 ∈ N (edge134 N b).1 := by
  cases b with
  | inl b => exact b.property.1
  | inr b => exact (hs _ _).mp b.property.1

theorem edge_range134 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i)
    {i j : C} (h : j ∈ N i) : (i,j) ∈ Set.range (edge134 N) := by
  obtain ⟨⟨b,u⟩,hu⟩ := label_range118 hs hn h
  cases u
  · exact ⟨.inl b,hu⟩
  · exact ⟨.inr b,hu⟩

def edge_equiv134 (hs : ∀ i j, j ∈ N i ↔ i ∈ N j) (hn : ∀ i, i ∉ N i) :
    (reps118 N ⊕ reps118 N) ≃ {a : C × C // a.2 ∈ N a.1} :=
  Equiv.ofBijective (fun b => ⟨edge134 N b,edge_allowed134 hs b⟩) (by
    constructor
    · exact fun _ _ he => edge_injective134 N (congrArg Subtype.val he)
    · rintro ⟨⟨i,j⟩,h⟩
      obtain ⟨b,hb⟩ := edge_range134 hs hn h
      exact ⟨b,Subtype.ext hb⟩)

def directedStep134 (N : C → Finset C) (M : ℝ) (p : marked118 C d)
    (b : reps118 N ⊕ reps118 N) : ℝ :=
  ((hist115 (fun i => (p.1,p.2 i)) (edge134 N b) : ℝ) - (d:ℝ)/M) / √((d:ℝ)/M)

theorem signed_hist134 (N : C → Finset C) (p : marked118 C d) (i : reps118 N) :
    signed134 N p i = (hist115 (fun k => (p.1,p.2 k)) i.val : ℝ) -
      hist115 (fun k => (p.1,p.2 k)) i.val.swap := by
  unfold signed134 increment118 hist115
  rw [←sum_boole,←sum_boole]
  simp only [Int.cast_sum, Int.cast_sub, apply_ite Int.cast, Int.cast_one, Int.cast_zero,
    sum_sub_distrib]
  congr 1
  all_goals
    refine sum_congr rfl fun k _ => ?_
    split <;> simp

theorem directed_rotate134 (N : C → Finset C) (M : ℝ) (p : marked118 C d)
    (hd : 0 < d) (hM : 0 < M) :
    rotate133 (reps118 N) *ᵥ directedStep134 N M p =
      Sum.elim (fun i => (√(2*(d:ℝ)/M))⁻¹ * signed134 N p i) (symmetricStep133 N M p) := by
  have he : √(2*(d:ℝ)/M) = √2 * √((d:ℝ)/M) := by
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num)]
  rw [rotate133,smul_mulVec,fromBlocks_mulVec,neg_mulVec,one_mulVec,one_mulVec]
  funext b
  cases b <;> simp only [Pi.smul_apply,smul_eq_mul,Sum.elim_inl,Sum.elim_inr,
    Pi.add_apply,Pi.neg_apply,Function.comp_apply,directedStep134,edge134,signed_hist134,
    symmetricStep133,he] <;> field_simp <;> ring

end PaperB.Overlap107
#print axioms PaperB.Overlap107.edge_injective134
#print axioms PaperB.Overlap107.edge_allowed134
#print axioms PaperB.Overlap107.edge_range134
#print axioms PaperB.Overlap107.edge_equiv134
#print axioms PaperB.Overlap107.signed_hist134
#print axioms PaperB.Overlap107.directed_rotate134
