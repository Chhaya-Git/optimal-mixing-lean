module
public import RepeatCount116

@[expose] public section

/-! Compress two equal letters to one. The two distinguished positions
are arbitrary distinct labelled ports, not necessarily consecutive. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset Draw84
set_option maxHeartbeats 1500000
variable {q d : ℕ} {j i k l : Fin q} {u v : Fin d}

theorem valid_indices116 (σ : Equiv.Perm (Fin d)) (j : Fin q) (z : Fin d → Fin q) :
    validOne114 j (z ∘ σ) ↔ validOne114 j z := by
  constructor
  · rintro ⟨hn,hc⟩
    refine ⟨?_,?_⟩
    · intro r
      obtain ⟨s,rfl⟩ := σ.surjective r
      exact hn s
    intro a ha
    obtain ⟨r,hr⟩ := hc a ha
    exact ⟨σ r,hr⟩
  rintro ⟨hn,hc⟩
  refine ⟨fun r => hn (σ r),?_⟩
  intro a ha
  obtain ⟨r,hr⟩ := hc a ha
  obtain ⟨s,rfl⟩ := σ.surjective r
  exact ⟨s,hr⟩

theorem both_indices116 (σ : Equiv.Perm (Fin d)) (j i k : Fin q) (u v : Fin d) :
    bothCount116 j i k u v = bothCount116 j i k (σ u) (σ v) := by
  let e : Equiv.Perm (Fin d → Fin q) := Equiv.arrowCongr σ (Equiv.refl _)
  rw [bothCount116,bothCount116,←sum_boole,←sum_boole]
  refine Fintype.sum_equiv e _ _ fun z => ?_
  have hz : validOne114 j (e z) ↔ validOne114 j z := valid_indices116 σ.symm j z
  have he (w : Fin d) : e z (σ w) = z w := congrArg z (σ.symm_apply_apply _)
  simp only [hz,he]

private theorem cons_repeat116 (j : Fin q) (z : Fin d → Fin q) (v : Fin d)
    (hv : z v = i) :
    validOne114 j (Fin.cons i z) ↔ validOne114 j z := by
  constructor
  · rintro ⟨hn,hc⟩
    refine ⟨fun r => by simpa using hn r.succ,?_⟩
    intro a ha
    obtain ⟨r,hr⟩ := hc a ha
    cases r using Fin.cases with
    | zero =>
      rw [Fin.cons_zero] at hr
      exact ⟨v,hv.trans hr⟩
    | succ r => exact ⟨r,by simpa using hr⟩
  rintro ⟨hn,hc⟩
  refine ⟨?_,?_⟩
  · intro r
    cases r using Fin.cases with
    | zero => simpa [hv] using hn v
    | succ r => simpa using hn r
  intro a ha
  obtain ⟨r,hr⟩ := hc a ha
  exact ⟨r.succ,by simpa using hr⟩

theorem compress_head116 (j i : Fin q) (v : Fin d) :
    bothCount116 j i i 0 v.succ = firstCount116 j i v := by
  rw [bothCount116,firstCount116,←sum_boole,←sum_boole,
    ←Equiv.sum_comp (Fin.consEquiv (n:=d) (fun _ => Fin q)),Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single i]
  · by_cases hv : z v = i
    · have hh : validOne114 j (Fin.consEquiv (n:=d) (fun _ => Fin q) (i,z)) ↔
          validOne114 j z := cons_repeat116 j z v hv
      simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,hh,hv,and_true]
    simp [Fin.consEquiv_apply,hv]
  · intro a _ ha
    simp [Fin.consEquiv_apply,ha]
  simp

theorem compress116 (j i : Fin q) {u v : Fin (d+1)} (hne : u ≠ v) :
    ∃ w : Fin d, bothCount116 j i i u v = firstCount116 j i w := by
  let σ := Equiv.swap u 0
  have hu : σ u = 0 := Equiv.swap_apply_left _ _
  rw [both_indices116 σ,hu]
  cases he : σ v using Fin.cases with
  | zero => exact (hne (σ.injective (hu.trans he.symm))).elim
  | succ w => exact ⟨w,compress_head116 j i w⟩

theorem repeat_count116 (hq : 3 ≤ q) (hi : i ≠ j) (hne : u ≠ v) :
    bothCount116 j i i u v = (((q:ℝ)-1)^(d-1) * p (d-1) (q-1))/((q:ℝ)-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos u).ne'
  obtain ⟨w,hw⟩ := compress116 j i hne
  rw [hw,first_count116 hq hi,Nat.succ_sub_one]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.valid_indices116
#print axioms PaperB.Overlap107.both_indices116
#print axioms PaperB.Overlap107.compress_head116
#print axioms PaperB.Overlap107.compress116
#print axioms PaperB.Overlap107.repeat_count116
