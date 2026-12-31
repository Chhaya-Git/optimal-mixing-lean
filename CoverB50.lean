module
public import BalanceB50

@[expose] public section

/-! Independent colour classes among nonisolated sites. The two
bounds on nonneighbours are assumptions on the ambient graph. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 PredictS50 Roots50 Usage50
open Draw44 (expect)
namespace CoverB50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P T W : ℝ}

open QuotaB50 SiteB50

def block (s : LState G L) (i : C) := univ.filter (users s i)

def avoid (A : Network V) (D : Finset V) (v : V) := ∀ y ∈ A.nb v, y ∉ D

def cover (A : Network V) (q : ℕ) (R ℓ W T : ℝ) :=
  let a := (Fintype.card V:ℝ)/q
  ∀ D : Finset V, Indep A D →
    ((1+W)*a ≤ D.card → mass (avoid A D)*(R/ℓ) ≤ a/128) ∧
    ((1-3*W)*a ≤ D.card → mass (avoid A D)*(1/(T*ℓ)) ≤ a/512)

def near (W : ℝ) (s : LState G L) (i : C) := (1-3*W)*mean V C ≤ (block s i).card

def isolated (G : Network V) (v : V) := ¬(G.nb v).Nonempty

omit [Fintype C] in
lemma independent (h : Column50.Induced G A) (s : LState G L) (i : C) :
    Indep A (block s i) := by
  intro y hy v hv hv'
  obtain ⟨hy,he⟩ := (mem_filter.mp hy).2
  obtain ⟨hy',he'⟩ := (mem_filter.mp hv').2
  exact s.1.2 _ _ (h.2 y hy v hv hy') (he.trans he'.symm)

lemma total (s : LState G L) :
    (∑ i, ((block s i).card:ℝ)) + mass (isolated G) = Fintype.card V := by
  have he (i : C) : ((block s i).card:ℝ) = mass (users s i) := (mass_eq_card _).symm
  simp only [he,mass]
  rw [sum_comm,← sum_add_distrib]
  refine (sum_congr rfl (fun v _ => ?_ : ∀ v ∈ univ,
      (∑ i, ind (users s i v)) + ind (isolated G v) = 1)).trans (by simp)
  rw [sum_eq_single (s.1.val v)]
  · by_cases h : (G.nb v).Nonempty <;> simp [users,h,isolated,ind]
  · intro i _ h; exact ind_neg fun e => h e.2.symm
  · simp

omit [Fintype C] in
lemma long (R ℓ : ℝ) (x : V) (s : LState G L) (i : C) (hf : few R ℓ s) :
    ((block s i).card:ℝ) ≤ actual R ℓ x s i + beta V ℓ + 1 := by
  have he : (∑ v, ind (v = x)) = 1 := by simp [ind]
  refine ((mass_eq_card (users s i)).symm.trans_le ?_).trans
    (add_le_add (add_le_add le_rfl (hf i)) he.le)
  rw [mass,actual,mass,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases h : users s i v
  · rw [ind_pos h]
    by_cases hv : v = x
    · rw [ind_pos hv]
      exact le_add_of_nonneg_left (add_nonneg (ind_nonneg _) (ind_nonneg _))
    rw [ind_neg hv,add_zero]
    by_cases hs : small R ℓ s v
    · rw [ind_pos (show shortUser R ℓ s i v from ⟨hs,h.2⟩)]
      exact le_add_of_nonneg_left (ind_nonneg _)
    rw [obs,ind_pos (show SiteB50.good R ℓ x s v ∧ s.1.val v = i from ⟨⟨hv,h.1,hs⟩,h.2⟩)]
    exact le_add_of_nonneg_right (ind_nonneg _)
  rw [ind_neg h]
  exact add_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)

lemma supported (h : Column50.Induced G A) (x : V) (s : LState G L) (i : C) (v : V)
    (hv : 0 < proj R ℓ x i v s) : avoid A (block s i) v := by
  unfold proj at hv
  split_ifs at hv with ht
  · have ha : i ∈ act L s v := by
      rw [Branch50.draw,Draw44.unif_p] at hv
      by_contra hn
      rw [ite_eq_right (by rw [Atom50.eff0]; exact hn)] at hv
      exact lt_irrefl _ hv
    intro y hy he
    have hu : users s i y := (mem_filter.mp he).2
    exact (mem_filter.mp ha).2 y (h.2 v ht.2.1 y hy hu.1) hu.2.symm
  exact (lt_irrefl _ hv).elim

end CoverB50
#print axioms CoverB50.total
#print axioms CoverB50.long
#print axioms CoverB50.supported
