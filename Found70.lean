module
public import Expect70
public import Discard70

@[expose] public section

noncomputable section
open scoped Classical
open Finset Real PaperB Star53
namespace Moment70
set_option maxHeartbeats 1600000
variable {Ω V : Type*} [Fintype Ω] [Fintype V] {μ : Ω → ℝ} {L : ℝ}

open Rare44 ScopeH50 CutsC50 GraphY50 EdgesT50
open CompareZ50 MultiplicityP50
variable {G : Network V} {A B S T : Finset V} {D : Links V}
  {d n m k p j : ℕ} {ℓ a b u t v ε : ℝ}


structure Test (n d k p : ℕ) (ℓ L v b a u ε : ℝ) : Prop where
  hd : 0 < d
  hk : 0 < k
  kn : k ≤ n
  pn : p ≤ n
  hl : 0 ≤ L
  hm : 2*L ≤ 1
  he : 1/(d:ℝ) + (2*((k:ℝ)+p)+3*d+4)/n ≤ ε
  hε : ε ≤ 1
  ha : 0 < a
  hb : 32*1024*ℓ*n < exp ℓ*k
  ht : 3*n*u ≤ 2*exp ℓ*k
  hv : exp ℓ/n * (k*L) ≤ v
  spare : n*a+(32*1024*ℓ*n/exp ℓ+p*exp (-L*u)) ≤ b

theorem found [Nonempty V] (h : Test (Fintype.card V) d k p ℓ L v b a u ε)
    (hc : CutsC50.Lower G ℓ 1024) (hf : ¬ Mean69.Miss G (exp ℓ) L v b) :
    ∃ T ∈ powersetCard k univ, high T p a L G := by
  unfold Mean69.Miss at hf
  push Not at hf
  obtain ⟨y,hy,hy',hs,hf⟩ := hf
  have e : k*L ≤ ∑ x, y x :=
    le_of_mul_le_mul_left (h.hv.trans hs) (by positivity)
  obtain ⟨T,ht,hT⟩ := rounding h.hk h.kn G y hy hy' e
  refine ⟨T,mem_powersetCard.mpr ⟨subset_univ _,ht⟩,
    post _ (fun x => (exp_pos _).le) h.ha.le ?_⟩
  intro S hS
  have hk : 0 < (T.card:ℝ) := Nat.cast_pos.mpr (ht.symm ▸ h.hk)
  have hd := discard hc h.hl hk (by rw [ht]; exact h.hb) (u:=u)
    (by rw [ht]; exact h.ht) hS.le
  change b < ∑ x, lap G y x at hf
  rw [← sum_sdiff (f:=response G L T) (subset_univ S)] at hT
  linarith only [h.spare,hf,hT,hd]

def err (n d k p : ℕ) (L ε a : ℝ) :=
  (Nat.choose n k:ℝ) * (exp (-priceCut n d L ε k p) / a^p)

theorem estimate [Nonempty V] (h : Test (Fintype.card V) d k p ℓ L v b a u ε) :
    EnsembleY50.uniform d (fun G : Network V =>
      CutsC50.Lower G ℓ 1024 ∧ ¬Mean69.Miss G (exp ℓ) L v b) ≤
       err (Fintype.card V) d k p L ε a := by
  refine le_trans (UnionH50.union d (powersetCard k univ) (fun T => high T p a L)
    (fun _ hg => found h hg.1 hg.2)) ?_
  unfold err
  have e : (Nat.choose (Fintype.card V) k:ℝ) =
      ((powersetCard k (univ (α:=V))).card:ℝ) := by rw [card_powersetCard,card_univ]
  rw [e,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun T ht => tail h.hd h.hk (mem_powersetCard.mp ht).2 h.hl h.hm
    h.he h.hε h.ha h.pn
#print axioms estimate

end Moment70
