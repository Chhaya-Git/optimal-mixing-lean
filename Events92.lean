module
public import Loads92
public import Tests92
public import Moments92

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Tables92
open Finset Real Rare44 Penalty87 HolesT50 MissT50 EdgesT50
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

/-- Number of required colours absent from the neighbourhood of x. -/
def missing (G : Network V) (c : V → α) (blank : α) (x : V) : ℕ :=
  ((required c blank x).filter fun i => neighbourCount G c x i = 0).card

private theorem ind_sum {β : Type*} (S : Finset β) (g : β → Prop) [DecidablePred g] :
    (∑ i ∈ S, ind (g i)) = ((S.filter g).card:ℝ) := by
  rw [← mul_one ((S.filter g).card:ℝ), ← nsmul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun i _ => by by_cases h : g i <;> simp [ind,h]

private theorem bit (P : Prop) : ind P = 0 ∨ ind P = 1 := by
  unfold ind
  split <;> simp

theorem miss_tail (d : ℕ) (hd : 2 ≤ d) (hn : (d:ℝ)^3 ≤ Fintype.card V)
    (c : V → α) (blank : α) (Y : Finset V)
    {A L : ℝ} (hA : ∀ x ∈ Y, A ≤ ∑ i ∈ required c blank x,
      exp (-mass d c univ i - 1)) :
    ExposeT50.prob ((d:ℝ)/Fintype.card V)
      (fun s => ∀ x ∈ Y, (missing (graph s) c blank x:ℝ) ≤ L) ≤
      exp (Y.card*(L/2-A/4)) := by
  obtain ⟨hp,hp'⟩ := edge_prob (by exact_mod_cast hd : 2 ≤ (d:ℝ)) hn
  refine graph_tail c blank Y (fun k s => ind (miss (holes c univ k) s)) _
    hp hp' (fun k _ h => MissT50.skip h) (fun _ _ => bit _) ?_ ?_
  · intro s hs x hx
    simp only [absent_iff, ind_sum]
    exact hs x hx
  · intro s x hx
    refine (hA x hx).trans (sum_le_sum fun i hi => ?_)
    have hm := absent_mean d hd hn c x i (required_ne hi) s
    rw [neg_mul, mul_comm ((d:ℝ)/Fintype.card V)] at hm
    exact hm

theorem sole_tail (d : ℕ) (hd : 2 ≤ d) (hn : (d:ℝ)^3 ≤ Fintype.card V)
    (c : V → α) (blank : α) (F Y : Finset V)
    {A L : ℝ} (hA : ∀ x ∈ Y, A ≤ ∑ i ∈ required c blank x,
      mass d c F i * exp (-mass d c univ i - 1)) :
    ExposeT50.prob ((d:ℝ)/Fintype.card V)
      (fun s => ∀ x ∈ Y, (released (graph s) c F (required c blank) x:ℝ) ≤ L) ≤
      exp (Y.card*(L/2-A/4)) := by
  obtain ⟨hp,hp'⟩ := edge_prob (by exact_mod_cast hd : 2 ≤ (d:ℝ)) hn
  refine graph_tail c blank Y (fun k s => ind (sole (holes c univ k) (holes c F k) s)) _
    hp hp' (fun k _ h => sole_skip (holes_sub c F k) h) (fun _ _ => bit _) ?_ ?_
  · intro s hs x hx
    simp only [sole_iff, ind_sum]
    exact hs x hx
  · intro s x hx
    refine (hA x hx).trans (sum_le_sum fun i hi => ?_)
    have hm := sole_mean d hd hn c F x i (required_ne hi) s
    rw [neg_mul, mul_comm ((d:ℝ)/Fintype.card V)] at hm
    exact hm

end PaperB.Tables92
#print axioms PaperB.Tables92.miss_tail
#print axioms PaperB.Tables92.sole_tail
