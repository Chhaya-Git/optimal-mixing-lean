module
public import Cross56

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

def joint (E : Finset V) (y : V) (s : Space i t) (p : Space i t × Space i t) :=
  ext E p.1 = ext E s ∧ ext E p.2 = ext E s ∧ y ∉ p.1.val ∧ y ∉ p.2.val

def exchange (g : Safe G E D y) (s : Space i t) (p : Space i t × Space i t) :=
  if h : joint D y s p then (cross g (s:=s) ⟨p,h⟩).val else p

lemma cancel (g : Safe G E D y) (s : Space i t) :
    Function.Involutive (exchange g s) := by
  intro p
  by_cases h : joint D y s p
  · let u : Twin D y s := ⟨p,h⟩
    have hv : joint D y s (cross g u).val := (cross g u).property
    rw [show exchange g s p = (cross g u).val by rw [exchange,dite_eq_left h]]
    change exchange g s (cross g u).val = _
    rw [exchange,dite_eq_left hv]
    exact congrArg Subtype.val (undo g u)
  simp [exchange,h]

def vac (y : V) (s : Space i t) := 1-occ y s

def coeff (b : ℝ) (D : Finset V) (y : V) (s : Space i t) (j : Space i t) :=
  K (mass b i t) (ext D) s j * vac y j

lemma off {p : Space i t × Space i t} (b : ℝ) (h : ¬ joint D y s p) :
    coeff b D y s p.1 * coeff b D y s p.2 = 0 := by
  unfold joint at h
  simp only [coeff,K,vac,occ]
  split_ifs <;> simp_all
end Local56
