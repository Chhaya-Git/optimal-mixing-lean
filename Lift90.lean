module
public import Joint90
public import DealScore90
public import Sum90

@[expose] public section
noncomputable section
open scoped Classical
namespace PaperB.Penalty87
open Finset Real SlotsBF50
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α] [Nonempty V]
  {d M : ℕ} (c : V → α) (blank : α) (F Y : Finset V) (R : V → Finset α)

def scoreProduct (G : Network V) (d : ℕ) (c : V → α) (F Y : Finset V)
    (R : V → Finset α) :=
  let t := profile c F Y
  ∏ i ∈ Y.image t, classScore G d c F Y R (Function.invFun t i)

/-- A bound is needed only on tables of simple graphs satisfying P.
The average on a fibre includes all deals in that fibre. -/
theorem lift_deals (P : Network V → Prop) {a K : ℝ} (ha : 0 < a) (hk : 0 ≤ K)
    (proper : ∀ G, P G → ∀ x, c x ≠ blank → ∀ y ∈ G.nb x, c y ≠ c x)
    (score : ∀ G, P G → a ≤ ∏ x ∈ Y, vertexScore G c F R x)
    (upper : ∀ G : Network V, (∀ x, (G.nb x).card = d) → P G → scoreProduct G d c F Y R ≤ K) :
    prob (fun e : Deals V d M => EdgeBL50.Simple (source e) univ ∧
        P (GraphBM50.network (source e))) * a ≤
      prob (d:=d) (m:=M) (succeeds (profileAllowed blank) (profile c F Y)) * K := by
  let t := profile c F Y
  let good (e : Deals V d M) := EdgeBL50.Simple (source e) univ ∧ P (GraphBM50.network (source e))
  let S (e : Deals V d M) := ∏ x ∈ Y, drawScore c F Y R e x
  let w (e : Deals V d M) := t ∘ source e
  have hn (e) : 0 ≤ S e := prod_nonneg fun x _ => wordScore_nonneg _ _
  have hw (e) (h : good e) : allowed (profileAllowed blank) (w e) ∧ a ≤ S e := by
    refine ⟨profile_allowed_of_proper e h.1 c blank F Y (proper _ h.2),?_⟩
    exact (score _ h.2).trans_eq (prod_congr rfl fun x _ =>
      (deal_word_score e h.1 c F Y R x).symm)
  have hu (e) (h : good e) :
      (∑ u ∈ fibre d M t (w e), S u) ≤
        ((fibre d M t (w e)).card:ℝ) * K := by
    exact (fibre_score c F Y R e h.1).trans_le (mul_le_mul_of_nonneg_left
      (upper _ (deal_regular e h.1) h.2) (Nat.cast_nonneg _))
  have hu' (e) (h : good e) (Z : Finset (Deals V d M)) (hz : Z = fibre d M t (w e)) :
      ∑ u ∈ Z, S u ≤ (Z.card:ℝ) * K := hz.symm ▸ hu e h
  have hl := sum_slices w good (allowed (profileAllowed blank)) S a K ha hk hn hw
    (fun e h => hu' e h _ (by ext u; simp [fibre,w]))
  unfold prob
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)

end PaperB.Penalty87
#print axioms PaperB.Penalty87.lift_deals
