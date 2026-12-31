module
public import Main146

@[expose] public section

/-! A legal partial deletion history can be completed. Every completed
reverse fill gives a proper start for the sampler, with the same accuracy
guarantees independent of the choices used in the fill. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset Results110
set_option maxHeartbeats 1500000
variable {n d k b q : ℕ} {G : Network (Fin n)}
  {xs : List (Fin n)} {c : Fin n → Fin b}

/-- Transport the two consecutive colour ranges to the input palette. -/
def start147 (h : k+b = q) (hf : Fill146 G b (skipped146 G k) xs c) :
    G.State (Fin q) :=
  ⟨fun v => Fin.cast h (combine146 G k c v), by
    intro x y hy he
    exact hf.combined x y hy (Fin.ext (congrArg (@Fin.val q) he))⟩

theorem first147 (h : k+b = q) (hf : Fill146 G b (skipped146 G k) xs c)
    {v : Fin n} {i : Fin k} (hv : greedy145 G k v = some i) :
    ((start147 h hf).val v).val = i.val := by
  simp only [start147,combine146,hv]
  rfl

theorem reserve147 (h : k+b = q) (hf : Fill146 G b (skipped146 G k) xs c)
    {v : Fin n} (hv : greedy145 G k v = none) :
    ((start147 h hf).val v).val = k + (c v).val := by
  simp only [start147,combine146,hv]
  rfl

/-- The relative error is controlled pointwise and the absolute error on
each event is bounded by the same tolerance. -/
def accurate147 (d : ℕ) (s : G.State (Fin q)) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1/2 → ∀ t : ℕ,
    (time d n η ≤ t ∨ timeCoefficient d * n * log ((n:ℝ)/η) ≤ t) →
      (∀ y : G.State (Fin q), |G.heat^[t] (atom139 y) s / G.uniform y - 1| ≤ η) ∧
      (∀ A : Finset (G.State (Fin q)),
        |G.heat^[t] (flag139 A) s - ∑ y ∈ A, G.uniform y| ≤ η)

theorem accurate_of147 (hm : estimates142 d G) (hq : Q d q)
    (s : G.State (Fin q)) : accurate147 d s := by
  intro η he hu t ht
  have hw := (hm.1 q hq).2.2.2.2 η he hu t
  rw [Fintype.card_fin] at hw
  have h := hw ht
  exact ⟨h s,variation139 he.le h s⟩

/-- Success from the input graph alone, uniformly over palettes, legal
deletion histories and reverse choices. The empty prefix is permitted. -/
def runs147 (d : ℕ) (G : Network (Fin n)) : Prop :=
  let b := 4*⌈(exp (log (d:ℝ)/4))^3⌉₊
  ∀ q, Q d q →
    let k := q-b
    ∃ h : k+b = q,
      (∀ xs, Prefix146 G b (skipped146 G k) xs →
        ∃ ys c, Fill146 G b (skipped146 G k) (xs ++ ys) c) ∧
      (∀ xs c, ∀ hf : Fill146 G b (skipped146 G k) xs c,
        accurate147 d (start147 h hf))

theorem runs_of147 (hs : starts146 d G) (hm : estimates142 d G) :
    runs147 d G := by
  unfold runs147
  intro b q hq k
  obtain ⟨h,_,he⟩ := hs q (palette146 hq)
  refine ⟨h,?_,fun _ _ hf => accurate_of147 hm hq (start147 h hf)⟩
  intro ys hp
  obtain ⟨zs,f,hf,_⟩ := he ys hp
  exact ⟨zs,f,hf⟩

end PaperB.Overlap107
#print axioms PaperB.Overlap107.start147
#print axioms PaperB.Overlap107.first147
#print axioms PaperB.Overlap107.reserve147
#print axioms PaperB.Overlap107.accurate_of147
#print axioms PaperB.Overlap107.runs_of147
