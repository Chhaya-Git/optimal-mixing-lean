module
public import Both111
public import Product111
public import Symm111

@[expose] public section

/-! A completed row or column makes the weighted sum vanish. If neither
side is complete, a successful leading letter is absent on both sides. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ} {x : Fin q → Fin q → ℝ}
variable {P : (Fin q × Fin q) → (Fin d → Fin q × Fin q) → ℝ}


variable {a : Cell q} {t : Cell q → ℝ}

theorem change_col111 (ht : Law t) (j : Fin q) : ∑ k, change111 t (k,j) = 0 := by
  simp only [change111,product111,sum_sub_distrib,←sum_mul,(lineRow_law ht).total,one_mul]
  exact sub_self _

theorem change_support111 (ht : Law t) (hs : ∀ b, 0 < t b → compat a b)
    (b : Cell q) (hb : change111 t b ≠ 0) : compat a b := by
  by_contra h
  have hz : t b = 0 := (ht.nn b).eq_or_lt.elim Eq.symm fun p => (h (hs b p)).elim
  have hprod : product111 t b = 0 := by
    by_cases hr : b.1 = a.1
    · have hrow : lineRow t b.1 = 0 :=
        sum_eq_zero fun j _ => (ht.nn (b.1,j)).eq_or_lt.elim Eq.symm fun p =>
          ((hs _ p).1 hr).elim
      rw [product111,hrow,zero_mul]
    have hc : b.2 = a.2 := by_contra fun hn => h ⟨hr,hn⟩
    have hcol : lineCol t b.2 = 0 :=
      sum_eq_zero fun i _ => (ht.nn (i,b.2)).eq_or_lt.elim Eq.symm fun p =>
        ((hs _ p).2 hc).elim
    rw [product111,hcol,mul_zero]
  exact hb (sub_eq_zero.mpr (hz.trans hprod.symm))

def supply111 (i k : Fin q) (w : Fin d → Fin q) :=
  ∀ l ≠ i, k = l ∨ ∃ j, w j = l

theorem supply_cons111 (a b : Cell q) (z : Fin d → Cell q) :
    valid a (Fin.cons b z) ↔ (compat a b ∧ ∀ j, compat a (z j)) ∧
      supply111 a.1 b.1 (fun j => (z j).1) ∧ supply111 a.2 b.2 (fun j => (z j).2) := by
  simp only [valid,supply111,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.cons_zero,
    Fin.cons_succ]

theorem supply_single111 {i k : Fin q} {w : Fin d → Fin q}
    (h : supply111 i k w) (hm : ¬ see111 i w) (j : Fin d) : w j ≠ k := by
  intro he
  refine hm fun l hl => ?_
  rcases h l hl with hkl|hw
  · exact ⟨j,he.trans hkl⟩
  exact hw

theorem mixed_event111 (a b : Cell q) (z : Fin d → Cell q) :
    both111 a b z ↔ valid a (Fin.cons b z) ∧
      ¬ see111 a.1 (fun j => (z j).1) ∧ ¬ see111 a.2 (fun j => (z j).2) := by
  constructor
  · rintro ⟨h,hmiss⟩
    have he := ((supply_cons111 _ _ _).mp h).1.1
    refine ⟨h,fun hr => ?_,fun hc => ?_⟩
    · obtain ⟨j,hj⟩ := hr _ he.1
      exact (hmiss j).1 hj
    obtain ⟨j,hj⟩ := hc _ he.2
    exact (hmiss j).2 hj
  rintro ⟨h,hr,hc⟩
  have hs := ((supply_cons111 _ _ _).mp h).2
  exact ⟨h,fun j => ⟨supply_single111 hs.1 hr j,supply_single111 hs.2 hc j⟩⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.mixed_event111
#print axioms PaperB.Overlap107.change_support111
