module
public import JSExpose

@[expose] public section

/-! Replace the fixed number of early ranks by genuine independent
Bernoulli marks without paying a conditioning loss. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset
set_option maxHeartbeats 1600000
variable {X : Type} [Fintype X] {n k : ℕ}

def front (k : ℕ) (x : Fin n) : Bool := decide (x.val < k)

lemma front_count (hk : k ≤ n) :
    HistBE50.freq (front (n:=n) k) true = k := by
  by_cases h : k = n
  · subst k
    simp [HistBE50.freq,front]
  have ht : k < n := lt_of_le_of_ne hk h
  have hh : (univ.filter fun x : Fin n => front k x = true) = Iio (⟨k,ht⟩ : Fin n) := by
    ext x
    simp [front,Fin.lt_def]
  simpa [HistBE50.freq,front,Fin.lt_def] using
    ((congrArg card hh).trans (Fin.card_Iio (⟨k,ht⟩ : Fin n)))

theorem sorted (g : X → Bool) :
    ∃ k ≤ Fintype.card X, ∃ r : Rank X, front k ∘ r = g := by
  have h := HistBE50.total g
  rw [Fintype.sum_bool] at h
  let k := HistBE50.freq g true
  have hk : k ≤ Fintype.card X := by unfold k; omega
  refine ⟨k,hk,HistBE50.orbit g (front k) ?_⟩
  have h' := HistBE50.total (front (n:=Fintype.card X) k)
  rw [Fintype.sum_bool,front_count hk,Fintype.card_fin] at h'
  funext b
  cases b
  · unfold k at h' ⊢; omega
  exact (front_count hk).symm

theorem iid_swap (p : Bool → ℝ) (F : (X → Bool) → ℝ) (σ : Equiv.Perm X) :
    ∑ g : X → Bool, iid118 p g * F (g ∘ σ) = ∑ g, iid118 p g * F g := by
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) _ _ ?_
  intro g
  change _ = iid118 p (g ∘ σ) * F (g ∘ σ)
  exact congrArg (· * F (g ∘ σ)) (Equiv.prod_comp σ (p ∘ g)).symm

theorem choose_cut (p : Bool → ℝ) (hp : ∀ b, 0 ≤ p b) (hu : ∑ b, p b = 1)
    (F : (X → Bool) → ℝ) :
    ∃ k ≤ Fintype.card X, ∑ r : Rank X, F (front k ∘ r) ≤
      Fintype.card (Rank X) * ∑ g, iid118 p g * F g := by
  have hne : (range (Fintype.card X + 1)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  let val := fun k => ∑ r : Rank X, F (front k ∘ r)
  obtain ⟨k,hk,hmin⟩ := exists_min_image _ val hne
  refine ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),?_⟩
  have hl (g : X → Bool) : val k ≤ ∑ σ : Equiv.Perm X, F (g ∘ σ) := by
    obtain ⟨t,ht,r,hr⟩ := sorted g
    refine (hmin t (mem_range.mpr (by omega))).trans_eq ?_
    symm
    apply Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl X) r)
    intro σ
    rw [←hr]
    rfl
  have total : ∑ g : X → Bool, iid118 p g = 1 := by
    have h := DrawO50.total (p:=p) ⟨hp,hu⟩ X
    simpa [DrawO50.E,DrawO50.weight,iid118] using h
  calc
    val k = ∑ g : X → Bool, iid118 p g * val k := by rw [←sum_mul,total,one_mul]
    _ ≤ ∑ g : X → Bool, iid118 p g * ∑ σ : Equiv.Perm X, F (g ∘ σ) :=
        sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hl g) (prod_nonneg fun _ _ => hp _)
    _ = _ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        simp_rw [iid_swap p F]
        rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,
          Fintype.card_equiv (Fintype.equivFin X),mul_sum]

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.choose_cut
