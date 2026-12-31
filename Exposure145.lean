module
public import Deal145
public import Inject145
public import Labels145

@[expose] public section

/-! A fresh row is a sample without replacement. Conditioning independent samples to be distinct costs at most a factor two. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 260000

open SlotsBF50 EdgeBL50 GraphBM50
variable {n d m k : ℕ} {v : Fin n}
variable {r : ℕ}

def missPrice145 (d k : ℕ) := 2 * exp (-(k:ℝ)*(1-1/(k:ℝ))^d)

def skipped145 (G : Network (Fin n)) (k : ℕ) :=
  @filter _ (fun v => greedy145 G k v = none) (fun _ => Classical.propDecidable _) univ

theorem unseen145 (hv : v.val + r ≤ n) (hr : 2*d ≤ r) :
    2*d^2 ≤ Fintype.card (Unseen145 v d) := by
  let f : Fin r × Fin d → Unseen145 v d := fun p =>
    ⟨(⟨v.val+p.1.val,by have h := p.1.isLt; omega⟩,p.2),by
      show v.val ≤ v.val + p.1.val
      omega⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Prod.ext
    · apply Fin.ext
      exact Nat.add_left_cancel (congrArg (fun p => p.val.1.val) h)
    exact congrArg (fun p => p.val.2) h
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  rw [sq,←mul_assoc]
  exact (Nat.mul_le_mul_right _ hr).trans hh

theorem frac145 {U : Type} [Fintype U] {P Q : U → Prop} {i : DecidablePred P}
    {j : DecidablePred Q} (h : ∀ x, P x → Q x) :
    ((@filter U P i univ).card:ℝ)/Fintype.card U ≤ ((@filter U Q j univ).card:ℝ)/Fintype.card U := by
  let _ := i
  let _ := j
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp hx).2⟩

theorem random_row145 {U : Type} [Fintype U] [Nonempty U] (f : Fin d ↪ U)
    (hd : 0 < d) (hk : 0 < k) (hu : 2*d^2 ≤ Fintype.card U) (mark : U → Option (Fin k))
    (B : Equiv.Perm U → Prop) (h : ∀ σ, B σ → ∀ i : Fin k, ∃ j, mark (σ (f j)) = some i) :
    ((univ.filter B).card:ℝ)/Fintype.card (Equiv.Perm U) ≤ missPrice145 d k := by
  let P := fun x : Fin d → U => ∀ i : Fin k, ∃ j, mark (x j) = some i
  refine le_trans ?_ ((inject145 f P hu hd).trans ?_)
  · exact frac145 h
  unfold missPrice145
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ (labels145 (d:=d) hk mark)
  exact frac145 (fun _ hx => hx)

theorem bridge145 {U : Type} {F F' : Fintype U} {P : U → Prop} {i j : DecidablePred P} {x : ℝ}
    (h : ((@filter U P i (@univ U F)).card:ℝ)/@Fintype.card U F ≤ x) :
    ((@filter U P j (@univ U F')).card:ℝ)/@Fintype.card U F' ≤ x := by
  cases Subsingleton.elim F F'
  cases Subsingleton.elim i j
  exact h

theorem row_bound145 (hd : 0 < d) (hk : 0 < k) (hv : v.val + r ≤ n) (hr : 2*d ≤ r)
    (e : Deals (Fin n) d m)
    (h : ∀ σ : Equiv.Perm (Unseen145 v d), miss145 k v (shift145 e σ) →
      ∀ i : Fin k, ∃ j, past145 e k v (σ (row145 v d j)) = some i) :
    ((univ.filter (fun σ : Equiv.Perm (Unseen145 v d) =>
      miss145 k v (shift145 e σ))).card:ℝ)/Fintype.card (Equiv.Perm (Unseen145 v d)) ≤
      missPrice145 d k := by
  let _ : Nonempty (Unseen145 v d) := ⟨row145 v d ⟨0,hd⟩⟩
  have hb := random_row145 (row145 v d) hd hk (unseen145 hv hr) (past145 e k v)
    (fun σ => miss145 k v (shift145 e σ)) h
  exact bridge145 (P:=fun σ : Equiv.Perm (Unseen145 v d) => miss145 k v (shift145 e σ)) hb

end PaperB.Overlap107
#print axioms PaperB.Overlap107.unseen145
#print axioms PaperB.Overlap107.frac145
#print axioms PaperB.Overlap107.random_row145
#print axioms PaperB.Overlap107.bridge145
#print axioms PaperB.Overlap107.row_bound145
