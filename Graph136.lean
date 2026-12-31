module
public import Main134
public import Weighted90

@[expose] public section

/-! Exact transfer from simple pairings to uniform regular graphs.
All functions are real valued, with no sign restriction. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset SlotsBF50 GraphBM50 ChoiceBM50
set_option maxHeartbeats 1900000

def simpleMass136 (d n : ℕ) :=
  ∑ σ : space125 d n, if simple125 d n σ then pairLaw125 d n σ else 0

def graphMean136 {V : Type} [Fintype V] (d : ℕ) (f : Network V → ℝ) :=
  (∑ G ∈ EnsembleY50.ensemble V d, f G) / (EnsembleY50.ensemble V d).card

theorem clean_sum136 {V : Type} [Fintype V] {d m : ℕ} (h : Fintype.card V*d = 2*m)
    (f : Network V → ℝ) :
    (∑ w ∈ clean V d m, f (network w)) =
      (∑ G ∈ EnsembleY50.ensemble V d, f G) * (FibersBM50.copies m:ℝ) := by
  have hs : Set.MapsTo (network (V:=V) (m:=m)) ↑(clean V d m)
      ↑(EnsembleY50.ensemble V d) := fun _ hw => GraphBM50.belongs hw
  rw [←sum_fiberwise_of_maps_to hs, sum_mul]
  refine sum_congr rfl fun G hG => ?_
  calc
    _ = ∑ _ ∈ (clean V d m).filter (fun w => network w = G), f G :=
      sum_congr rfl fun w hw => congrArg f (mem_filter.mp hw).2
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,clean,FibersBM50.fiber h hG,mul_comm]

private theorem custom136 {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    (h : Y → I) (F : (X → I) → ℝ) (a : X ≃ Y) (T : Fintype (X ≃ Y)) :
    (∑ e ∈ @univ (X ≃ Y) T, F (h ∘ e)) / (@Fintype.card (X ≃ Y) T : ℝ) =
      (∑ g ∈ HistBE50.slice X (HistBE50.freq h), F g) /
        (HistBE50.slice X (HistBE50.freq h)).card := by
  convert Penalty87.weighted_fraction h F a using 2
  all_goals congr 2
  all_goals exact Subsingleton.elim _ _

theorem shuffle_graph136 {V : Type} [Fintype V] {d m : ℕ} (e : Deals V d m)
    (f : Network V → ℝ) :
    (∑ σ : Equiv.Perm (V × Fin d), if EdgeBL50.Simple (source (e.trans σ)) univ then
      f (network (source (e.trans σ))) else 0) / Fintype.card (Equiv.Perm (V × Fin d)) =
      (∑ w ∈ clean V d m, f (network w)) / (PrefixBL50.words V d m).card := by
  let R (w : Slots m → V) := if EdgeBL50.Simple w univ then f (network w) else 0
  have hw := custom136 (Prod.fst : V × Fin d → V) R e (inferInstance : Fintype (Deals V d m))
  rw [ChoiceBM50.law] at hw
  rw [clean,PrefixBL50.tested,sum_filter, Fintype.card_congr (permDeals115 e)]
  refine Eq.trans ?_ hw
  exact congrArg (fun s : ℝ => s / Fintype.card (Deals V d m))
    (Equiv.sum_comp (permDeals115 e) (fun e => R (Prod.fst ∘ e)))

theorem perm_graph136 {d n : ℕ} (h : Even (n*d)) (f : Network (Fin n) → ℝ) :
    (∑ σ, pairLaw125 d n σ * (if simple125 d n σ then
      f (network (source ((deal125 h).trans σ))) else 0)) =
      (∑ w ∈ clean (Fin n) d (n*d/2), f (network w)) /
        (PrefixBL50.words (Fin n) d (n*d/2)).card := by
  simp only [simple125,dite_eq_left h,pairLaw125,uniformWeight125,
    one_div,inv_mul_eq_div,←sum_div]
  convert shuffle_graph136 (deal125 h) f using 2
  all_goals congr 2
  all_goals exact Subsingleton.elim _ _

theorem simple_eq136 {d n : ℕ} (h : Even (n*d)) :
    simpleMass136 d n = ((clean (Fin n) d (n*d/2)).card:ℝ) /
      (PrefixBL50.words (Fin n) d (n*d/2)).card := by
  simpa only [simpleMass136,mul_ite,mul_one,mul_zero,sum_const,
    nsmul_eq_mul] using perm_graph136 h (fun _ => 1)

theorem graph136 {d n : ℕ} (h : Even (n*d)) (f : Network (Fin n) → ℝ) :
    (∑ σ, pairLaw125 d n σ * (if simple125 d n σ then
      f (network (source ((deal125 h).trans σ))) else 0)) =
      simpleMass136 d n * graphMean136 d f := by
  rw [perm_graph136 h f,clean_sum136 (size125 h),simple_eq136 h,ChoiceBM50.full (size125 h),
    graphMean136,Nat.cast_mul]
  by_cases hp : (EnsembleY50.ensemble (Fin n) d).card = 0
  · simp [card_eq_zero.mp hp]
  have hn : ((EnsembleY50.ensemble (Fin n) d).card:ℝ) ≠ 0 := by exact_mod_cast hp
  have hw := SimpleBM50.positive (size125 h)
  field_simp

theorem simple_lower136 {d n : ℕ} (h : Even (n*d)) (hd : 0 < d) (hn : 4*(d+1) ≤ n) :
    exp (-4*(d:ℝ)^2) ≤ simpleMass136 d n := by
  rw [simple_eq136 h,le_div_iff₀ (SimpleBM50.positive (size125 h)),mul_comm]
  exact RateBL50.bound (Fin n) hd (size125 h) (by simpa using hn)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.clean_sum136
#print axioms PaperB.Overlap107.shuffle_graph136
#print axioms PaperB.Overlap107.perm_graph136
#print axioms PaperB.Overlap107.simple_eq136
#print axioms PaperB.Overlap107.graph136
#print axioms PaperB.Overlap107.simple_lower136
