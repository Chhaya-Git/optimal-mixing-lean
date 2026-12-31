module
public import Network53

@[expose] public section

noncomputable section
open scoped Classical
open Finset PaperB
namespace Star53
set_option maxHeartbeats 1300000
variable {V : Type*} [Fintype V] {G : Network V}


variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {L : ℝ}

lemma agree {f g : Ω → ℝ} (h : ∀ x, μ x ≠ 0 → f x = g x) :
    mean μ f = mean μ g := by
  refine sum_congr rfl fun x _ => ?_
  by_cases e : μ x = 0
  · rw [e,zero_mul,zero_mul]
  rw [h x e]

def bill (L Q b r : ℝ) := 76*r^2 + 1152*L*(b^2*Q)
def kernel (b g p q : ℝ) := b*g/(1-p-q)

structure Local (μ : Ω → ℝ) (L : ℝ) (h b g p q X Y r s : Ω → ℝ) : Prop where
  nn : ∀ i, 0 ≤ μ i
  norm : ∑ i, μ i = 1
  star : ∃ (t u : ℝ) (v : Side μ L t u) (w : Side μ L u t),
    mean μ h = v.a*w.a/(1-t-u) ∧
    ∀ i, μ i ≠ 0 →
      b i = v.b i ∧ g i = w.b i ∧ p i = v.P i ∧ q i = w.P i ∧
      X i = v.Q i ∧ Y i = w.Q i ∧ r i = v.r i ∧ s i = w.r i

theorem local_bound {h b g p q X Y r s : Ω → ℝ} (c : Local μ L h b g p q X Y r s)
    (hL : L ≤ 1/4) :
    mean μ (fun i => kernel (b i) (g i) (p i) (q i)) ≤
      mean μ h + (mean μ (fun i => bill L (X i) (b i) (r i)) +
       mean μ (fun i => bill L (Y i) (g i) (s i))) := by
  obtain ⟨t,u,v,w,eh,ev⟩ := c.star
  have ex := Side.compare v w c.nn c.norm hL
  have h₁ : mean μ (fun i => kernel (b i) (g i) (p i) (q i)) =
      mean μ (fun i => v.b i*w.b i/(1-v.P i-w.P i)) := by
    refine agree fun i a => ?_
    obtain ⟨b₁,b₂,p₁,p₂,-⟩ := ev i a
    rw [kernel,b₁,b₂,p₁,p₂]

  have h₂ : mean μ (fun i => bill L (X i) (b i) (r i)) =
      mean μ (fun i => bill L (v.Q i) (v.b i) (v.r i)) := by
    refine agree fun i a => ?_
    obtain ⟨b₁,_,_,_,x,_,r₁,_⟩ := ev i a
    rw [b₁,x,r₁]
  have h₃ : mean μ (fun i => bill L (Y i) (g i) (s i)) =
      mean μ (fun i => bill L (w.Q i) (w.b i) (w.r i)) := by
    refine agree fun i a => ?_
    obtain ⟨_,b₂,_,_,_,y,_,r₂⟩ := ev i a
    rw [b₂,y,r₂]
  rw [h₁,h₂,h₃,eh,← add_assoc]
  simp only [bill,add,scalar]
  exact ex.trans (add_le_add (add_le_add le_rfl (v.cost_le c.nn hL)) (w.cost_le c.nn hL))

def Split (μ : Ω → ℝ) (L : ℝ) (h b g p q X Y r s : Ω → ℝ) :=
  ∃ K : Ω → Ω → ℝ, (∀ f, mean μ (fun i => mean (K i) f) = mean μ f) ∧
    ∀ i, Local (K i) L h b g p q X Y r s

theorem cond_bound {h b g p q X Y r s : Ω → ℝ} (a : ∀ i, 0 ≤ μ i)
    (c : Split μ L h b g p q X Y r s) (hL : L ≤ 1/4) :
    mean μ (fun i => kernel (b i) (g i) (p i) (q i)) ≤
      mean μ h + (mean μ (fun i => bill L (X i) (b i) (r i)) +
       mean μ (fun i => bill L (Y i) (g i) (s i))) := by
  obtain ⟨K,stat,loc⟩ := c
  have e := mono a fun i => local_bound (loc i) hL
  rw [add,add,stat,stat,stat,stat] at e
  exact e
#print axioms cond_bound
end Star53
