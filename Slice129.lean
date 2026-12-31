module
public import Walk129

@[expose] public section

/-! If all visited vertices have exactly two ports, any two tours through
the same vertex must have the same support. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Finset
set_option maxHeartbeats 1500000

variable {V : Type} {d j k : ℕ} {p : V × Fin d → V × Fin d}
    {x : tour127 V d j} {y : tour127 V d k}

private theorem full_site129 (hx : good127 x) {s : Finset (V × Fin d)}
    (hxs : support127 x ⊆ s)
    (ht : ∀ v ∈ s.image Prod.fst, (s.filter fun z => z.1 = v).card ≤ 2)
    {z w : V × Fin d} (hz : z ∈ support127 x) (hw : w ∈ s) (he : w.1 = z.1) :
    w ∈ support127 x := by
  have hh : ((support127 x).filter fun u => u.1 = z.1).card = 2 := by
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hz
    change ((support127 x).filter fun u => u.1 = (x i).1).card = 2
    rw [at_site129 hx i]
    have hne : port127 x i false ≠ port127 x i true :=
      fun h => hx.2 i (congrArg Prod.snd h)
    simp [hne]
  have hf : (support127 x).filter (fun u => u.1 = z.1) = s.filter (fun u => u.1 = z.1) :=
    eq_of_subset_of_card_le (filter_subset_filter _ hxs)
      ((ht z.1 (mem_image_of_mem _ (hxs hz))).trans_eq hh.symm)
  have hm : w ∈ s.filter (fun u => u.1 = z.1) := mem_filter.mpr ⟨hw,he⟩
  rw [←hf] at hm
  exact (mem_filter.mp hm).1

theorem slice129 (hp : Function.Involutive p) (hx : runs127 p x) (hy : runs127 p y)
    (hxy : support127 x ≠ support127 y) {i : Fin (j+1)} {l : Fin (k+1)}
    (he : (x i).1 = (y l).1) (s : Finset (V × Fin d))
    (hxs : support127 x ⊆ s) (hys : support127 y ⊆ s)
    (ht : ∀ v ∈ s.image Prod.fst, 2 ≤ (s.filter fun z => z.1 = v).card) :
    2*(s.image Prod.fst).card < s.card := by
  by_contra! h
  have bound : ∀ v ∈ s.image Prod.fst, (s.filter fun z => z.1 = v).card ≤ 2 := by
    intro v hv
    by_contra! hlt
    have hm : Set.MapsTo Prod.fst ↑s ↑(s.image Prod.fst) :=
      fun z hu => show z.1 ∈ s.image Prod.fst from mem_image_of_mem Prod.fst (show z ∈ s from hu)
    apply (not_lt_of_ge h)
    rw [card_eq_sum_card_fiberwise hm,mul_comm,←smul_eq_mul,←sum_const]
    exact sum_lt_sum ht ⟨v,hv,hlt⟩
  have h1 := port_mem127 x i true
  have h2 := port_mem127 y l true
  have hcommon := full_site129 hx.1 hxs bound h1 (hys h2) he.symm
  apply hxy
  apply Subset.antisymm
  · exact walk129 hp hx (fun _ hz => stable129 hp hy hz)
      (fun _ hz _ hw eh => full_site129 hy.1 hys bound hz (hxs hw) eh) h2 hcommon
  exact walk129 hp hy (fun _ hz => stable129 hp hx hz)
    (fun _ hz _ hw eh => full_site129 hx.1 hxs bound hz (hys hw) eh) hcommon h2

end PaperB.Overlap107
#print axioms PaperB.Overlap107.slice129
