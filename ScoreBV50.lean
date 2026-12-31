module
public import AverageBV50

@[expose] public section

/-! Identify the clipped statistic on simple graphs. -/
noncomputable section
open scoped Classical
open Finset Real PaperB TiltBO50 DrawO50 SlotsBF50 EnsembleY50 RangeF50
namespace ScoreBV50
set_option maxHeartbeats 1800000
variable {V I : Type*} [Fintype V] [Fintype I] {G : Network V}
    {f g : V → ℝ} {p a b : I → ℝ} {X Y S T : Finset V}
    {n d m k q : ℕ} {ℓ r D A B L z : ℝ} {x w t σ : ℝ} {i j : ℤ}

open EdgeBL50 GraphBM50 OrbitBV50 PermutationBV50

def row (G : Network V) (f : V → ℝ) (x : V) := ∑ y ∈ G.nb x, f y

def avg (G : Network V) (X : Finset V) (f : V → ℝ) :=
  (∑ x ∈ X, row G f x) / X.card

def res (G : Network V) (X : Finset V) (d : ℕ) (f : V → ℝ) (x : V) :=
  (row G f x - avg G X f) / √(d:ℝ)

def score (G : Network V) (X : Finset V) (d : ℕ) (L : ℝ) (f : V → ℝ) :=
  ∑ x ∈ X, ClipBV50.clip L (res G X d f x)

variable {u : V → I} {e : Deals V d m}

omit [Fintype I] in
lemma entries (h : Simple (source e) univ) (X : Finset V) (x : X) (a : I → ℝ) (u : V → I) :
    ∑ j : Fin d, a (labels X u e (x,j)) = row (network (source e)) (a ∘ u) x := by
  let v (j : Fin d) := e.symm (x.val,j)
  have hx (j : Fin d) : source e (v j) = x := by simp [v,source]
  refine sum_bij (fun j _ => source e (mate (v j))) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun j _ => (EdgeBL50.adjacent h).mpr ⟨v j,hx j,rfl⟩
  · intro j _ k _ h'
    have he := point h ((hx j).trans (hx k).symm) h'
    exact congrArg Prod.snd (e.symm.injective he)
  intro y hy
  obtain ⟨s,hs,he⟩ := (EdgeBL50.adjacent h).mp hy
  have hi : v (e s).2 = s := by
    apply e.injective
    rw [show v (e s).2 = e.symm (x.val,(e s).2) from rfl,e.apply_symm_apply]
    exact Prod.ext hs.symm rfl
  exact ⟨(e s).2,mem_univ _,by rwa [hi]⟩

lemma mean_eq (hd : 0 < d) (h : Simple (source e) univ) (X : Finset V) (a : I → ℝ) (u : V → I) :
    (d:ℝ)*mean a (labels X u e) = avg (network (source e)) X (a ∘ u) := by
  rw [mean,PermutationBV50.dist,FormBO50.average,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    Fintype.sum_prod_type,avg]
  simp only [entries h X, Nat.cast_mul]
  rw [← sum_attach X]
  rw [← mul_div_assoc,mul_comm (X.card:ℝ),mul_div_mul_left _ _ (by positivity)]
  rfl

theorem identity (hd : 0 < d) (h : Simple (source e) univ) (X : Finset V)
    (a : I → ℝ) (u : V → I) (L : ℝ) :
    RowsBV50.total L (mean a (labels X u e)) a (labels X u e) =
      score (network (source e)) X d L (a ∘ u) := by
  rw [score,← sum_attach,RowsBV50.total]
  refine sum_congr rfl fun x _ => ?_
  rw [RowBV50.value,entries h X,mean_eq hd h]
  rfl

end ScoreBV50
#print axioms ScoreBV50.identity
