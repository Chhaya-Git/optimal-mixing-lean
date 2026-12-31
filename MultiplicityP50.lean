module
public import DirectionsP50

@[expose] public section

/-! The two sets in a cut may overlap. An edge then contributes
zero, one or two to the directed count. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Rare44 EnsembleY50 ScopeH50 CutsC50
open GraphY50 EdgesT50
namespace MultiplicityP50
set_option maxHeartbeats 1700000
variable {V : Type*} [Fintype V] {G : Network V} {A B : Finset V} {D : Links V}
  {d n m : ℕ} {ℓ p a b u t : ℝ}

def arrow (A B : Finset V) (e : V × V) := ind (e.1 ∈ B ∧ e.2 ∈ A)
def mult (A B : Finset V) (e : V × V) := arrow A B e + arrow A B e.swap

omit [Fintype V] in
lemma range (A B : Finset V) (e : V × V) :
    0 ≤ mult A B e ∧ mult A B e ≤ 2 := by
  unfold mult arrow ind
  split_ifs <;> norm_num

omit [Fintype V] in
lemma count (G : Network V) (A : Finset V) (v : V) :
    CutsC50.count G A v = ∑ y ∈ G.nb v, ind (y ∈ A) := by
  have he : (G.nb v).filter (fun y => y ∈ A) = G.nb v ∩ A := by ext; simp
  calc 
    _ = ∑ _ ∈ (G.nb v).filter (fun y => y ∈ A), (1:ℝ) := by simp [he,CutsC50.count]
    _ = _ := by rw [sum_filter]; exact sum_congr rfl fun y _ => by by_cases hy : y ∈ A <;> simp [hy,ind]

lemma arcs (G : Network V) (A B : Finset V) :
    (∑ e ∈ ArcsZ50.arcs G, arrow A B e) = edges G A B := by
  rw [ArcsZ50.arcs,ArcsZ50.out,sum_filter,sum_product,edges,
    ← Fintype.sum_ite_mem B (fun v => CutsC50.count G A v)]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter,show univ.filter (fun y => (v,y).2 ∈ G.nb (v,y).1) = G.nb v by simp]
  by_cases hv : v ∈ B
  · simp [arrow,hv,count]
  simp [arrow,hv,ind]

lemma total (h : D ⊆ GraphY50.all V) (A B : Finset V) :
    ∑ e ∈ D, mult A B e = edges (graphOf D) A B :=
  (DirectionsP50.sum h (arrow A B)).symm.trans (arcs _ _ _)

lemma inside (A B : Finset V) {e : V × V} (he : e ∈ GraphY50.all V)
    (hu : e ∉ keys (A ∪ B)) : mult A B e = 0 := by
  have hm := ends he
  have hv : ¬(e.1 ∈ A ∪ B ∧ e.2 ∈ A ∪ B) :=
    fun h => hu (by rw [hm.1]; exact EdgesT50.mem.mpr ⟨h.1,h.2,hm.2⟩)
  unfold mult arrow
  simp only [Prod.fst_swap,Prod.snd_swap,mem_union] at *
  rw [ind_neg (by tauto),ind_neg (by tauto),zero_add]

lemma complete (A B : Finset V) :
    (A.card:ℝ)*B.card-B.card ≤ ∑ e ∈ keys (A ∪ B), mult A B e := by
  rw [sum_subset (EdgesT50.subset (A ∪ B)) (fun _ => inside A B),← GraphY50.all,total (Subset.refl _),edges]
  have ht : ∀ y : V, (A.card:ℝ)-1 ≤ CutsC50.count (graphOf (GraphY50.all V)) A y := by
    intro y
    have he : (graphOf (GraphY50.all V)).nb y ∩ A = A.erase y := by
      ext z
      simp [edgeOf,GraphY50.mem,ne_comm]
    rw [CutsC50.count,he,sub_le_iff_le_add]
    exact_mod_cast (show A.card ≤ (A.erase y).card+1 by
      have := pred_card_le_card_erase (s:=A) (a:=y)
      omega)
  refine le_trans ?_ (sum_le_sum (s:=B) fun y _ => ht y)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

end MultiplicityP50
#print axioms MultiplicityP50.total
#print axioms MultiplicityP50.complete
