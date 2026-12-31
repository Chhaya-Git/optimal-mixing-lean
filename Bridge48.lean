module
public import Near48
public import Middle44

@[expose] public section

/-! Keep at least thirteen ordinary walk steps between the two boundary
edges, for centres at distance above 32. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Locality45 Series48 Resolve45
namespace Bridge48
variable {V : Type*} {G : Network V} {x z : V} {n m : ℕ}

lemma join (h : reach G n x z) {y : V} (e : reach G m z y) :
    reach G (n + m) x y := by
  induction m generalizing y with
  | zero =>
    rw [reach_zero] at e
    subst y; exact h
  | succ m ih =>
    rcases (reach_succ G m z y).mp e with he|⟨w,hw,he⟩
    · exact mono (Nat.le_succ _) (ih he)
    · exact Locality45.step (ih he) hw

lemma reverse (h : reach G n x z) : reach G n z x := by
  induction n generalizing z with
  | zero => exact (reach_zero _ _ _).mpr ((reach_zero _ _ _).mp h).symm
  | succ n ih =>
    rcases (reach_succ G n x z).mp h with he|⟨w,hw,he⟩
    · exact mono (Nat.le_succ _) (ih he)
    · have hz : reach G 1 z w := step ((reach_zero _ _ _).mpr rfl) ((G.sym _ _).mp hw)
      rw [Nat.add_comm]
      exact join hz (ih he)

lemma gap (h : ¬ reach G 32 x z) {i j u v : V}
    (hi : reach G 6 x i) (hj : reach G 12 z j)
    (hu : u ∈ G.nb i) (hv : v ∈ G.nb j) : ¬ reach G 12 u v := by
  intro h'
  have ha := step hi ((G.sym _ _).mp hu)
  have hb := step hj ((G.sym _ _).mp hv)
  exact h (join (join ha h') (reverse hb))

variable [Fintype V] {M Y : V → V → ℝ}

lemma tail_nn (hm : ∀ i j, 0 ≤ M i j) (hy : ∀ i j, 0 ≤ Y i j)
    (k : ℕ) (u v : V) : 0 ≤ tail M Y k u v := by
  induction k generalizing u with
  | zero => exact hy u v
  | succ k ih => exact sum_nonneg fun w _ => mul_nonneg (hm u w) (ih w)

lemma long (hy : Resolvent M Y) (supp : ∀ i j, j ∉ G.nb i → M i j = 0)
    (k : ℕ) (u v : V) (hg : ¬ reach G k u v) :
    Y u v = tail M Y (k+1) u v := by
  have huv : u ≠ v := fun h => hg (mono (Nat.zero_le _) ((reach_zero _ _ _).mpr h))
  induction k generalizing u with
  | zero =>
    have he := hy.left u v
    rw [ite_eq_right huv, zero_add] at he
    exact he
  | succ k ih =>
    have he := hy.left u v
    rw [ite_eq_right huv, zero_add] at he
    refine he.trans ?_
    rw [tail]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ G.nb u
    · have h1 : reach G 1 u w := step ((reach_zero _ _ _).mpr rfl) ((G.sym _ _).mp hw)
      have far : ¬ reach G k w v := fun hc => hg (by rw [Nat.add_comm]; exact join h1 hc)
      rw [ih w far (fun h => far (mono (Nat.zero_le _) ((reach_zero _ _ _).mpr h)))]
    · rw [supp u w hw, zero_mul, zero_mul]

lemma entry {A Z D : V → V → ℝ} {ρ : ℝ}
    (hA : ∀ x y, 0 ≤ A x y) (hD : ∀ x y, A x y ≤ D x y)
    (hr : Resolvent A Z) (hρ : 0 ≤ ρ) (hs : ρ ≤ 1/2)
    (h : contraction A ρ) (k : ℕ) (x z : V) :
    Z x z ≤ front D k x z + 2*ρ^k := by
  refine (Series48.split hA hD hr k x z).trans (add_le_add le_rfl ?_)
  exact le_of_sq_le_sq ((single_le_sum (f := fun i => tail A Z k i z ^ 2)
    (fun i _ => sq_nonneg _) (mem_univ x)).trans (tail_sq hr hρ hs h k z)) (by positivity)

end Bridge48
#print axioms Bridge48.long
#print axioms Bridge48.entry
