module
public import Patch56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Independent44 Lift52
open Star53 (act)
variable {C : Type*} {G : Network V} {S : V → Finset C}
    {i : C} {t : LState G S} {x y : V} {b : ℝ} {s r : Space i t}

variable {E D : Finset V}

def Twin (D : Finset V) (y : V) (s : Space i t) :=
    {p : Space i t × Space i t //
       ext D p.1 = ext D s ∧ ext D p.2 = ext D s ∧ y ∉ p.1.val ∧ y ∉ p.2.val}

lemma patch_ext (e : ext D s = ext D r) {j : Space i t}
    (h : j.val = patch E s.val r.val) : ext D j = ext D s := by
  refine out.mpr fun v hv => ?_
  by_cases hv' : v ∈ E
  · rw [h,in_patch hv'];exact (out.mp e v hv).symm
  rw [h,off_patch hv']

lemma patch_nil (a : y ∉ s.val) (b : y ∉ r.val) :
    y ∉ patch E s.val r.val := by
  simp [patch,a,b]

def cross (g : Safe G E D y) (p : Twin D y s) : Twin D y s :=
  let f := p.property
  let h := f.1.trans f.2.1.symm
  let u : Space i t := ⟨_, patched g h f.2.2.2⟩
  let v : Space i t := ⟨_, patched g h.symm f.2.2.1⟩
  ⟨(u,v), (patch_ext (E:=E) h rfl).trans f.1, (patch_ext (E:=E) h.symm rfl).trans f.2.1,
    patch_nil f.2.2.1 f.2.2.2, patch_nil f.2.2.2 f.2.2.1⟩

theorem undo (g : Safe G E D y) (p : Twin D y s) : cross g (cross g p) = p :=
  Subtype.ext (Prod.ext (Subtype.ext (back _ _ _)) (Subtype.ext (back _ _ _)))
end Local56
