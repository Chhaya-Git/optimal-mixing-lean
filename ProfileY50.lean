module
public import TransportY50

@[expose] public section

/-! Move one degree unit from a coordinate above the target
to a coordinate below it. The total deficit decreases by one. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 BitsT50
namespace ProfileY50
set_option maxHeartbeats 1400000
variable {V E : Type*} [Fintype V] {p : ℝ} {a b y v : V} {n d k m : ℕ}

def slide (f : V → ℕ) (a b : V) (v : V) :=
  f v - (if v = a then 1 else 0) + (if v = b then 1 else 0)

def deficit (f : V → ℕ) (d : ℕ) := ∑ v, (d - f v)

variable {f : V → ℕ}

lemma sites (ht : ∑ v, f v = Fintype.card V * d) (h : f ≠ fun _ => d) :
    (∃ a, d < f a) ∧ ∃ b, f b < d := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp h
  change f v ≠ d at hv
  have hd : ∑ _ : V, d = Fintype.card V * d := by simp
  constructor
  · by_contra! hn
    have he := sum_lt_sum (s:=univ) (f:=f) (g:=fun _ => d) (fun y _ => hn y)
      ⟨v,mem_univ _,lt_of_le_of_ne (hn v) hv⟩
    rw [ht,hd] at he
    exact lt_irrefl _ he
  by_contra! hn
  have he := sum_lt_sum (s:=univ) (f:=fun _ => d) (g:=f) (fun y _ => hn y)
    ⟨v,mem_univ _,lt_of_le_of_ne (hn v) (Ne.symm hv)⟩
  rw [ht,hd] at he
  exact lt_irrefl _ he

lemma total (ha : d < f a) (b : V) : ∑ v, slide f a b v = ∑ v, f v := by
  have he (v : V) :
      slide f a b v + (if v = a then 1 else 0) = f v + (if v = b then 1 else 0) := by
    unfold slide
    by_cases hv : v = a
    · subst v; rw [ite_eq_left rfl]; omega
    simp [hv]
  have hs := sum_congr (s₁:=univ) rfl fun v _ => he v
  simpa [sum_add_distrib] using hs

lemma step (ha : d < f a) (hb : f b < d) :
    deficit (slide f a b) d < deficit f d := by
  have he (v : V) :
      d - slide f a b v + (if v = b then 1 else 0) = d - f v := by
    unfold slide
    by_cases hv : v = a
    · subst v
      have hn : a ≠ b := by rintro rfl; omega
      rw [ite_eq_left rfl,ite_eq_right hn]
      omega
    by_cases hv' : v = b
    · subst v
      rw [ite_eq_right hv,ite_eq_left rfl]
      omega
    simp [hv,hv']
  have hs := sum_congr (s₁:=univ) rfl fun v _ => he v
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at hs
  unfold deficit
  omega

end ProfileY50
#print axioms ProfileY50.sites
#print axioms ProfileY50.step
