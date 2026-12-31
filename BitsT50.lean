module
public import Cuts50Replay

@[expose] public section

/-! Expose independent Bernoulli coordinates in any order.
All expectations here are finite. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44
namespace BitsT50
set_option maxHeartbeats 1100000
variable {E I V C : Type*} {p a b M R : ℝ}

abbrev Bits (E : Type*) := E → Bool

def set (s : Bits E) (e : E) (i : Bool) : Bits E :=
  fun k => if k = e then i else s k

def step (p : ℝ) (e : E) (f : Bits E → ℝ) (s : Bits E) : ℝ :=
  p * f (set s e true) + (1-p) * f (set s e false)

def mean (p : ℝ) : List E → (Bits E → ℝ) → Bits E → ℝ
  | [], f => f
  | e::l, f => mean p l (step p e f)

variable {f g : Bits E → ℝ} {s : Bits E} {e k : E} {l : List E}

lemma set_same (s : Bits E) (e : E) (i : Bool) : set s e i e = i := by simp [set]

lemma set_diff (s : Bits E) (h : k ≠ e) (i : Bool) : set s e i k = s k := by simp [set,h]

lemma commute (s : Bits E) (h : k ≠ e) (i j : Bool) :
    set (set s e i) k j = set (set s k j) e i := by
  funext y
  by_cases hy : y = k
  · subst y
    simp [set,h]
  simp [set,hy]

lemma step_comm (p : ℝ) (h : k ≠ e) (f : Bits E → ℝ) :
    step p e (step p k f) = step p k (step p e f) := by
  funext s
  simp only [step,commute s h]
  ring

lemma mono (hp : 0 ≤ p) (hp' : p ≤ 1) (h : ∀ s, f s ≤ g s) (l : List E) (s : Bits E) :
    mean p l f s ≤ mean p l g s := by
  induction l generalizing f g with
  | nil => exact h s
  | cons e l ih =>
    refine ih fun t => add_le_add (mul_le_mul_of_nonneg_left (h _) hp)
      (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr hp'))

lemma const (p : ℝ) (l : List E) (a : ℝ) (s : Bits E) : mean p l (fun _ => a) s = a := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he : step p e (fun _ => a) = fun _ => a := by funext t; unfold step; ring
    rw [mean,he,ih]

lemma nn (hp : 0 ≤ p) (hp' : p ≤ 1) (h : ∀ s, 0 ≤ f s) (l : List E) (s : Bits E) :
    0 ≤ mean p l f s :=
  (const p l 0 s).symm.le.trans (mono hp hp' h l s)

lemma add (p : ℝ) (l : List E) (f g : Bits E → ℝ) (s : Bits E) :
    mean p l (fun t => f t + g t) s = mean p l f s + mean p l g s := by
  induction l generalizing f g with
  | nil => rfl
  | cons e l ih =>
    have he : step p e (fun t => f t + g t) = fun t => step p e f t + step p e g t := by
      funext t; unfold step; ring
    rw [mean,he,ih,mean,mean]

lemma mul (p : ℝ) (l : List E) (a : ℝ) (f : Bits E → ℝ) (s : Bits E) :
    mean p l (fun t => a * f t) s = a * mean p l f s := by
  induction l generalizing f with
  | nil => rfl
  | cons e l ih =>
    have he : step p e (fun t => a * f t) = fun t => a * step p e f t := by
      funext t; unfold step; ring
    rw [mean,he,ih,mean]

lemma append (p : ℝ) (l k : List E) (f : Bits E → ℝ) :
    mean p (l++k) f = mean p k (mean p l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons e l ih => exact ih _

lemma perm (p : ℝ) {l k : List E} (h : l.Perm k) (f : Bits E → ℝ) :
    mean p l f = mean p k f := by
  induction h generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap e k l =>
    by_cases he : e = k
    · subst e; rfl
    simp only [mean,step_comm p he]
  | trans _ _ ih₁ ih₂ => exact (ih₁ _).trans (ih₂ _)

end BitsT50
#print axioms BitsT50.mono
#print axioms BitsT50.perm
