module
public import Atom50

@[expose] public section

/-! The bound for a child allows short-list neighbours. Condition
on the colours they draw and apply the atom bound to the others. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44
open AtomBudget50 RootFlow50
namespace Long50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}
    {A : Finset V} {x v y : V} {ℓ K R : ℝ}

def small (R ℓ : ℝ) (s : LState G L) (y : V) := R / ℓ < 1 / ((act L s y).card:ℝ)

def many (R ℓ : ℝ) (s : LState G L) (y : V) :=
  exp ℓ / ℓ^3 < (((G.nb y).filter (small R ℓ s)).card:ℝ)

theorem atom (H : Frame G L ℓ K) (hR : 1 ≤ R) (hc : 2 * cap R ≤ ℓ)
    (s : LState G L) (hy : y ∈ Shape45.I G v v x)
    (hk : ¬many R ℓ s y) (i : C) : (output s y v).p i ≤ cap R / ℓ := by
  let S := Shape45.Y G v y
  let A := S.filter (fun z => ¬small R ℓ s z)
  let D := S \ A
  have hs : A ⊆ S := filter_subset _ _
  have hi : Indep G S := Shape45.Y_indep G hy
  have he : A ∪ D = S := union_sdiff_of_subset hs
  have hd : Disjoint A D := disjoint_sdiff_self_right
  have hI : Indep G (A ∪ D) := he.symm ▸ hi
  have hA : Indep G A := Split45.indep_mono hi hs
  have hD : Indep G D := Split45.indep_mono hI subset_union_right
  have hy' : A ⊆ G.nb y := hs.trans (erase_subset _ _)
  have cnt : ((G.nb y \ A).card:ℝ) ≤ 1 + exp ℓ / ℓ^3 := by
    let T := (G.nb y).filter (small R ℓ s)
    have sub : G.nb y \ A ⊆ insert v T := by
      intro z hz
      obtain ⟨hz,ha⟩ := mem_sdiff.mp hz
      refine mem_insert.mpr (or_iff_not_imp_left.mpr fun hn => mem_filter.mpr ⟨hz,?_⟩)
      exact of_not_not fun h => ha (mem_filter.mpr ⟨mem_erase.mpr ⟨hn,hz⟩,h⟩)
    have h1 : ((G.nb y \ A).card:ℝ) ≤ (T.card:ℝ) + 1 := by
      exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)
    exact h1.trans ((add_le_add (le_of_not_gt hk) le_rfl).trans_eq (add_comm _ _))
  rw [prob,show Shape45.Y G v y = A ∪ D from he.symm,Split45.split_expect L 0 hI hd]
  refine Forecast45.supp_avg _ ((experiment L D 0).nonneg s)
    ((experiment L D 0).stochastic s) (fun t ht => ?_)
  refine Atom50.atom H hR hc hA hy' t cnt ?_ i
  intro z hz
  rw [act_congr L hi (hs hz) (fun w hw => (Root44.support L 0 hD ht).1 w
    (fun e => hw (mem_sdiff.mp e).1))]
  exact le_of_not_gt (mem_filter.mp hz).2

lemma count (H : Frame G L ℓ K) (R : ℝ) (s : LState G L) :
    mass (many R ℓ s) ≤ ℓ^3 * mass (small R ℓ s) := by
  have h1 : 0 < ℓ := H.pos
  have hh (y : V) : ind (many R ℓ s y) * (exp ℓ/ℓ^3) ≤
      ∑ z ∈ G.nb y, ind (small R ℓ s z) := by
    by_cases h : many R ℓ s y
    · rw [ind_pos h,one_mul]
      simp only [ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact le_of_lt h
    rw [ind_neg h,zero_mul]
    exact sum_nonneg fun _ _ => ind_nonneg _
  have ht := sum_le_sum (s:=univ) fun y _ => hh y
  rw [← sum_mul,Square50.transpose (G:=G) (fun _ z => ind (small R ℓ s z))] at ht
  have hv : mass (many R ℓ s) * (exp ℓ/ℓ^3) ≤ exp ℓ * mass (small R ℓ s) := by
    refine ht.trans ?_
    rw [mass,mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (H.deg z) (ind_nonneg _)
  field_simp at hv
  linarith only [hv]

end Long50
#print axioms Long50.atom
#print axioms Long50.count
