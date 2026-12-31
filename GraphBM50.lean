module
public import RateBL50

@[expose] public section

/-! The frequencies of a simple endpoint word are exactly the degrees of its graph. -/
noncomputable section
open scoped Classical
open Finset Real SlotsBF50 HistBE50 EdgesT50 GraphY50 PaperB EdgeBL50 PrefixBL50 EnsembleY50
namespace GraphBM50
set_option maxHeartbeats 1800000
variable {V : Type*} [Fintype V] {n d m : ℕ}
    {G : Network V} {w : Slots m → V} {i j k : Fin m} {S : Finset (Fin m)}
    {x y z a b u v : V} {s t : Slots m}

def network (w : Slots m → V) := graphOf (code w)

lemma point (h : Simple w univ) (hs : w s = w t) (ht : w (mate s) = w (mate t)) :
    s=t := by
  have he : link w s.1 = link w t.1 := by
    rw [← EdgeBL50.ends _ s,← EdgeBL50.ends _ t,hs,ht]
  have qi : s.1=t.1 := h.2 (mem_univ _) (mem_univ _) he
  rcases s with ⟨i,b⟩
  rcases t with ⟨j,c⟩
  change i=j at qi
  subst j
  cases b <;> cases c
  · rfl
  · exact False.elim (h.1 i (mem_univ _) hs)
  · exact False.elim (h.1 i (mem_univ _) hs.symm)
  rfl

lemma degree (h : Simple w univ) (x : V) : freq w x = ((network w).nb x).card := by
  refine card_bij (fun t _ => w (mate t)) ?_ ?_ ?_
  · intro t ht
    exact (EdgeBL50.adjacent h).mpr ⟨t,(mem_filter.mp ht).2,rfl⟩
  · intro t ht s hs he
    exact point h ((mem_filter.mp ht).2.trans (mem_filter.mp hs).2.symm) he
  intro y hy
  obtain ⟨t,h₁,h₂⟩ := (EdgeBL50.adjacent h).mp hy
  exact ⟨t,mem_filter.mpr ⟨mem_univ _,h₁⟩,h₂⟩

lemma belongs (h : w ∈ tested V d univ) : network w ∈ ensemble V d := by
  obtain ⟨he,hs⟩ := PrefixBL50.mem.mp h
  exact EnsembleY50.mem.mpr (fun x => (degree hs x).symm.trans (congrFun he x))

lemma size (h : Fintype.card V*d=2*m) (hg : G ∈ ensemble V d) : (encode G).card = m := by
  have hh := DegreeY50.handshake (encode_sub G)
  have he : ∀ x : V, DegreeY50.deg (encode G) x = d :=
    fun x => by rw [DegreeY50.deg,decode,EnsembleY50.mem.mp hg]
  simp only [he,sum_const,card_univ,smul_eq_mul,h] at hh
  omega

end GraphBM50
#print axioms GraphBM50.belongs
