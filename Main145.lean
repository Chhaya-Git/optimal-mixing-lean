module
public import Average145
public import History145
public import Exposure145
public import Many145

@[expose] public section

/-! At most twice the reserve threshold are skipped except on a small set of simple regular graphs. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 440000

open SlotsBF50 EdgeBL50 GraphBM50
variable {n d m k : ℕ} {v : Fin n}
variable {r : ℕ}

theorem deal_tail145 (hd : 0 < d) (hk : 0 < k) (hr : 2*d ≤ r) :
    prob (fun e : Deals (Fin n) d m => 2*r ≤ (skipped145 (network (source e)) k).card) ≤
      (n.choose r:ℝ) * (missPrice145 d k)^r := by
  have hp : 0 ≤ missPrice145 d k := by unfold missPrice145; positivity
  refine many145 hp (fun x : Fin n => miss145 (m:=m) (d:=d) k x) r ?_
  intro v hv S hS
  refine average145 hp v (fun e : Deals (Fin n) d m => ∀ x ∈ S, miss145 k x e) (miss145 k v) ?_ ?_
  · intro e σ
    exact forall_congr' fun x => forall_congr' fun hx =>
      congrArg (fun z => z = none) (past_eq145 e σ k x (hS x hx)) |>.to_iff
  · intro e
    exact row_bound145 hd hk hv hr e (fun σ => hit145 e σ k)

theorem deals_mono145 {V : Type} [Fintype V] {P Q : Deals V d m → Prop} (h : ∀ e, P e → Q e) :
    prob P ≤ prob Q := by
  unfold prob
  exact frac145 h

theorem skip_tail145 (hd : 0 < d) (hk : 0 < k) (hr : 2*d ≤ r)
    (hn : 4*(d+1) ≤ n) (he : Even (n*d)) :
    EnsembleY50.uniform d (fun G : Network (Fin n) => 2*r ≤ (skipped145 G k).card) ≤
      exp (4*(d:ℝ)^2) * ((n.choose r:ℝ) * (missPrice145 d k)^r) := by
  obtain ⟨m,hm⟩ := he
  have hs : Fintype.card (Fin n)*d = 2*m := by rw [Fintype.card_fin,hm,two_mul]
  have ht := SimpleBM50.conditioning hd hs (by simpa using hn)
    (fun G : Network (Fin n) => 2*r ≤ (skipped145 G k).card)
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at ht
  refine ht.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (deal_tail145 (n:=n) (m:=m) hd hk hr)) (exp_pos _).le)
  exact deals_mono145 (fun _ h => h.2)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.deal_tail145
#print axioms PaperB.Overlap107.deals_mono145
#print axioms PaperB.Overlap107.skip_tail145
