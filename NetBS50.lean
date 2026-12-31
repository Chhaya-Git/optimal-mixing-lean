module
public import TailBS50

@[expose] public section

/-! An absolute quadratic bound valid on the entire truncated integer ball. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 ScalarBO50 SlotsBF50 EnsembleY50 RangeF50
namespace NetBS50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {a b p f g y u : V → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w σ : ℝ} {i j : ℤ}

open TailBS50 GridBS50

def integral (x : ℝ) := ∃ j : ℕ, |x| = j

lemma zero : integral 0 := ⟨0,by simp⟩

lemma encode (hx : integral x) (hb : |x| ≤ k) :
    ∃ t : Label k, GridBS50.val t = x := by
  obtain ⟨j,hj⟩ := hx
  have he : j ≤ k := Nat.cast_le.mp (hj ▸ hb)
  exact ⟨(RawBQ50.colorSign x,⟨j,Nat.lt_succ_of_le he⟩),
    show CodeBP50.sign _ * (j:ℝ) = x by rw [← hj,mul_comm,RawBQ50.sign]⟩

def event (d : ℕ) (ℓ : ℝ) (G : Network V) :=
  ∀ a : V → ℝ, (∀ i, integral (a i)) → (∀ i, |a i| ≤ ℓ^24) →
    energy a ≤ 1024*Fintype.card V →
    |form G (d/(Fintype.card V:ℝ)) a a| ≤ 4992*√(d:ℝ)*Fintype.card V

theorem probability (H : Range (Fintype.card V) d q ℓ) (h : Fintype.card V*d=2*m) :
    uniform d (fun G : Network V => ¬event d ℓ G) ≤ 2*exp (-(Fintype.card V:ℝ)/4) := by
  rw [two_mul]
  refine (UnionH50.two d ?_).trans (add_le_add (side H h (by norm_num : |(1:ℝ)|=1))
    (side H h (by norm_num : |(-1:ℝ)|=1)))
  intro G hg
  unfold event at hg
  push Not at hg
  obtain ⟨a,ha,hb,he,hf⟩ := hg
  have hi (i : V) : |a i| ≤ ⌊ℓ^24⌋₊ := by
    obtain ⟨j,hj⟩ := ha i
    rw [hj]
    exact Nat.cast_le.mpr (Nat.le_floor ((le_of_eq hj.symm).trans (hb i)))
  choose w hw using fun i => encode (ha i) (hi i)
  have hw' : GridBS50.val ∘ w = a := funext hw
  rcases le_or_gt 0 (form G (d/(Fintype.card V:ℝ)) a a) with hu|hu
  · rw [abs_of_nonneg hu] at hf
    left
    exact ⟨w,by rwa [hw'],by simpa only [one_mul,hw'] using hf⟩
  rw [abs_of_neg hu] at hf
  right
  refine ⟨w,by rwa [hw'],?_⟩
  rw [hw',show (fun i => -1*GridBS50.val i) ∘ w = fun i => -a i by funext i;simp [hw]]
  simp only [form,mul_neg,sum_neg_distrib]
  exact hf

end NetBS50
#print axioms NetBS50.probability
