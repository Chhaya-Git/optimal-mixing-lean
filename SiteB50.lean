module
public import QuotaB50

@[expose] public section

/-! One-site redraw preserves the available list. Test the joint
event of a long list and current colour i, off the mark and isolates. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace SiteB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

def lab1 (G : Network V) (L : V → Finset C) (x v : V) :=
  lab (G:=G) L (if v = x then ∅ else {v}) 0

def good (R ℓ : ℝ) (x : V) (s : LState G L) (v : V) :=
  v ≠ x ∧ (G.nb v).Nonempty ∧ ¬small R ℓ s v

def obs (R ℓ : ℝ) (x : V) (i : C) (v : V) (s : LState G L) :=
  ind (good R ℓ x s v ∧ s.1.val v = i)

def proj (R ℓ : ℝ) (x : V) (i : C) (v : V) (s : LState G L) :=
  if good R ℓ x s v then (Branch50.draw s v).p i else 0

def actual (R ℓ : ℝ) (x : V) (s : LState G L) (i : C) := ∑ v, obs R ℓ x i v s
def predicted (R ℓ : ℝ) (x : V) (s : LState G L) (i : C) := ∑ v, proj R ℓ x i v s

lemma unit (R ℓ : ℝ) (x v : V) (s : LState G L) : ∑ i, obs R ℓ x i v s ≤ 1 := by
  rw [sum_eq_single (s.1.val v)]
  · exact (Copy50.indicator _ _).2
  · intro i _ h; exact ind_neg (fun e => h e.2.symm)
  · simp

lemma p_bound (R ℓ : ℝ) (x : V) (s : LState G L) (i : C) (v : V) :
    0 ≤ proj R ℓ x i v s ∧ proj R ℓ x i v s ≤ (Branch50.draw s v).p i := by
  unfold proj
  split_ifs
  · exact ⟨(Branch50.draw s v).pos i,le_rfl⟩
  exact ⟨le_rfl,(Branch50.draw s v).pos i⟩

theorem project (R ℓ : ℝ) (x : V) (s : LState G L) (i : C) (v : V) :
    expect (Fibre44.redraw (lab1 G L x v)) (obs R ℓ x i v) s = proj R ℓ x i v s := by
  by_cases hv : v = x
  · subst v
    simp [Draw44.expect,obs,good,proj,ind]
  rw [lab1,ite_eq_right hv]
  let X := experiment (G:=G) L {v} 0
  have h : expect X (obs R ℓ x i v) s =
      if good R ℓ x s v then X.hit (fun t => t.1.val v = i) s else 0 := by
    split_ifs with hg
    · refine sum_congr rfl fun t _ => ?_
      rcases (X.nonneg s t).eq_or_lt with he|he
      · rw [← he,zero_mul,zero_mul]
      have ha := act_congr L (Telescope49.single G v) (mem_singleton_self _)
        (Root44.support L 0 (Telescope49.single G v) he).1
      have ht : good R ℓ x t v := by
        unfold good small
        rw [ha]
        exact hg
      simp only [obs,ht,true_and]
    refine sum_eq_zero fun t _ => ?_
    rcases (X.nonneg s t).eq_or_lt with he|he
    · rw [← he,zero_mul]
    have ha := act_congr L (Telescope49.single G v) (mem_singleton_self _)
      (Root44.support L 0 (Telescope49.single G v) he).1
    have ht : ¬good R ℓ x t v := by
      unfold good small
      rw [ha]
      exact hg
    simp [obs,ht,ind]
  refine h.trans ?_
  unfold proj X
  rw [site_law L 0 (Telescope49.single G v) s (mem_singleton_self _) i,
    Branch50.draw,Draw44.unif_p]
  split_ifs <;> simp

end SiteB50
#print axioms SiteB50.project
