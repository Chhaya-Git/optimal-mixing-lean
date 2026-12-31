module
public import Observe56

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Local56
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

variable {A B : Type*} {p : Ω → A} {q : Ω → B} {i j : Ω}

def finer (p : Ω → A) (q : Ω → B) := ∀ i j, p i = p j → q i = q j
def reads (p : Ω → A) (f : Ω → ℝ) := ∀ i j, p i = p j → f i = f j

lemma known (μ : Ω → ℝ) (p : Ω → A) (f : Ω → ℝ) : reads p (avg μ p f) := by
  intro i j h
  rw [avg,avg,con h]

lemma pull {f : Ω → ℝ} (hf : reads p f) (g : Ω → ℝ) :
    avg μ p (fun i => f i * g i) j = f j * avg μ p g j := by
  rw [avg,avg,← scalar]
  exact agree (fun i hi => by rw [hf i j (matchK hi)])

lemma project (h : ∀ j, 0 < μ j) {f : Ω → ℝ} (hf : reads p f) (g : Ω → ℝ) :
    mean μ (fun i => f i * avg μ p g i) = mean μ (fun i => f i * g i) := by
  simp_rw [← pull hf]
  exact preserve h p _

lemma idem (h : ∀ j, 0 < μ j) {f : Ω → ℝ} (hf : reads p f) (i : Ω) : avg μ p f i = f i := by
  rw [avg]
  exact (agree (g:=fun _ => f i) fun j hj => hf _ _ (matchK hj)).trans (constant (stoch h p i) _)

lemma numerator (h : ∀ j, 0 < μ j) (p : Ω → A) (f : Ω → ℝ) (i : Ω) :
    avg μ p f i * denom μ p i = mean μ (fun j => (if p j = p i then 1 else 0)*f j) := by
  rw [avg,mean,mean,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hs := strict h p i
  by_cases he : p j = p i
  · simp only [K,he,ite_true,one_mul]
    field_simp
  simp [K,he]

lemma tower (h : ∀ j, 0 < μ j) (e : finer p q) (f : Ω → ℝ) (i : Ω) :
    avg μ q (avg μ p f) i = avg μ q f i := by
  apply mul_right_cancel₀ (strict h q i).ne'
  rw [numerator h,numerator h]
  refine project (p:=p) h ?_ _
  intro j k hj
  simp only [e j k hj]

lemma shrink (h : ∀ j, 0 < μ j) (p : Ω → A) (f : Ω → ℝ) :
    mean μ (fun i => avg μ p f i ^ 2) ≤ mean μ (fun i => f i ^ 2) := by
  have e : mean μ (fun i => avg μ p f i ^ 2) = mean μ (fun i => avg μ p f i * f i) := by
    simp only [sq]
    exact project h (known μ p f) f
  have t := mono (fun i => (h i).le) (fun i =>
    show 2 * (avg μ p f i * f i) ≤ avg μ p f i ^ 2 + f i ^ 2 by nlinarith [sq_nonneg (avg μ p f i - f i)])
  rw [scalar,Star53.add,← e] at t
  linarith only [t]
end Local56
