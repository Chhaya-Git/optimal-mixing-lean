module
public import FibersBM50

@[expose] public section

/-! The conditional law on simple words projects to the uniform regular graph law. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 HistBE50 EdgesT50 GraphY50 PaperB EdgeBL50 PrefixBL50 EnsembleY50
namespace ChoiceBM50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {n d m : ℕ}
    {G : Network V} {w : Slots m → V} {i j k : Fin m} {S : Finset (Fin m)}
    {x y z a b u v : V} {s t : Slots m}

open FibersBM50 GraphBM50

def clean (V : Type*) [Fintype V] (d m : ℕ) := tested V d (univ : Finset (Fin m))

lemma number (h : Fintype.card V*d=2*m) (P : Network V → Prop) :
    ((clean V d m).filter (fun w => P (network w))).card =
      ((ensemble V d).filter P).card * copies m := by
  have hs : Set.MapsTo (network (V:=V) (m:=m)) ↑((clean V d m).filter (fun w => P (network w)))
      ↑((ensemble V d).filter P) := by
    intro w hw
    obtain ⟨hw,hp⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨belongs hw,hp⟩
  rw [card_eq_sum_card_fiberwise hs,← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun G hG => ?_
  obtain ⟨hG,hP⟩ := mem_filter.mp hG
  refine Eq.trans ?_ (fiber h hG)
  congr 1
  ext w
  simp only [clean,mem_filter]
  exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,t.2.symm ▸ hP⟩,t.2⟩⟩

lemma full (h : Fintype.card V*d=2*m) : (clean V d m).card = (ensemble V d).card*copies m := by
  simpa using number h (fun _ => True)

lemma uniform (h : Fintype.card V*d=2*m) (P : Network V → Prop) :
    EnsembleY50.uniform d P =
      (((clean V d m).filter (fun w => P (network w))).card:ℝ)/(clean V d m).card := by
  have hp : 0 < copies m := Nat.mul_pos (Nat.factorial_pos _) (by positivity)
  rw [number h,full h,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by positivity)]
  rfl

lemma law (d : ℕ) :
    freq (Prod.fst : V × Fin d → V) = fun _ => d := by
  funext x
  rw [HistBE50.sum,Fintype.sum_prod_type]
  simp [apply_ite Finset.card]

lemma projection (h : Fintype.card V*d=2*m) (P : (Slots m → V) → Prop) :
    prob (fun e : Deals V d m => P (source e)) =
      (((words V d m).filter P).card:ℝ)/(words V d m).card := by
  have he := ProjectBE50.fraction Prod.fst P (Fintype.equivOfCardEq (size h))
  rw [law,slots] at he
  rw [prob,count h,words]
  refine Eq.trans ?_ he
  congr 3
  ext e
  simp [ProjectBE50.hits,Function.comp_def]
  rfl

end ChoiceBM50
#print axioms ChoiceBM50.uniform
#print axioms ChoiceBM50.projection
