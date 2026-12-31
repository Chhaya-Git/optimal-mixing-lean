module
public import Event142

@[expose] public section

/-! One-colour indicator test without normalising the function. The entropy is log q divided by q. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags Flags.Secant
variable {V : Type} [Fintype V] {G : Network V} {q : ℕ} {K : ℝ}

def test143 (v : V) (i : Fin q) (s : G.State (Fin q)) : ℝ :=
  if s.val v = i then 1 else 0

omit [Fintype V] in
theorem square143 (v : V) (i : Fin q) :
    (fun s : G.State (Fin q) => (test143 v i s)^2) = test143 v i := by
  funext s
  unfold test143
  split <;> norm_num

theorem entropy143 (v : V) (i : Fin q)
    (h : tot G.uniform (test143 v i) = 1/(q:ℝ)) :
    ent G.uniform (test143 v i) = 1/(q:ℝ)*log q := by
  have hz (s : G.State (Fin q)) : plog (test143 v i s) = 0 := by
    unfold test143 plog
    split <;> simp
  simp only [ent,hz,h,mul_zero,sum_const_zero,zero_sub]
  simp only [plog,one_div,log_inv,mul_neg,neg_neg]

def logSob143 (G : Network V) (q : ℕ) (K : ℝ) :=
  ∀ f : G.State (Fin q) → ℝ, ent G.uniform (fun s => f s ^ 2) ≤
    K * ∑ x, ∑ i, G.uniform i * (f i - G.draw x f i)^2

def tensor143 (G : Network V) (q : ℕ) (K : ℝ) :=
  ∀ f : G.State (Fin q) → ℝ, (∀ s, 0 ≤ f s) → ent G.uniform f ≤
    K * ∑ x, ∑ i, G.uniform i *
      (G.draw x (fun j => plog (f j)) i - plog (G.draw x f i))

omit [Fintype V] in
theorem sum_test143 (v : V) (s : G.State (Fin q)) :
    ∑ i : Fin q, test143 v i s = 1 := by simp [test143]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.square143
#print axioms PaperB.Overlap107.entropy143
#print axioms PaperB.Overlap107.sum_test143
