module
public import JSGroupCount
public import JSTailEarly

@[expose] public section

/-! The union over ordered colour pairs needs only marginal estimates,
regardless of dependence between different pairs. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.Peel
open Finset SlotsBF50 Real
set_option maxHeartbeats 1650000

variable {q n m d : ℕ} {f : Fin n → Fin q} {w : Slots m → Fin q}

def detects (d : ℕ) (f : Fin n → Fin q) (w : Slots m → Fin q)
    (z : Label (Fin q)) (C : Stub (Fin n) d → Label (Fin q))
    (g : Stub (Fin n) d → Bool) :=
  z.2 ≠ z.1 ∧ JSTail.classBad d z.1 z.2 (JSCore.fraction d q)
    (rowLaw d f w z.1) (rowWord f z.1 C g)

lemma risk_commute (d : ℕ) (f : Fin n → Fin q) (w : Slots m → Fin q) (p : Bool → ℝ) :
    (∑ g, iid118 p g * riskMass d f w g) =
      ∑ C ∈ assignments d f w, JSTail.mass (iid118 p) (unsafeBits f C) := by
  unfold riskMass JSTail.mass
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun C _ => ?_
  refine sum_congr rfl fun g _ => ?_
  by_cases h : unsafeBits f C g <;> simp [h]

lemma union_detects (hd : 0 < d) (hz : coreZone150 d q) (hn : 0 < n)
    (hb : JSCore.balanced (JSCore.fraction d q) (JSCore.classes f))
    {C : Stub (Fin n) d → Label (Fin q)} (hc : C ∈ assignments d f w)
    {p : Bool → ℝ} (hp : Law p) :
    JSTail.mass (iid118 p) (unsafeBits f C) ≤
      ∑ z, JSTail.mass (iid118 p) (detects d f w z C) := by
  have hw := JSTail.iid_law (V:=Stub (Fin n) d) hp
  refine le_trans ?_ (JSTail.union_mass hw (fun z => detects d f w z C))
  unfold JSTail.mass
  refine sum_le_sum fun g _ => ?_
  by_cases he : unsafeBits f C g
  · obtain ⟨i,j,hi,hj⟩ := bad_row hd hz hn hb hc he
    have hh : ∃ z, detects d f w z C g := ⟨(i,j),hi,hj⟩
    simp [he,hh]
  rw [ite_eq_right he]
  split
  · exact hw.nn g
  exact le_rfl

theorem union_rows (hd : 0 < d) (hz : coreZone150 d q) (hn : 0 < n)
    (hb : JSCore.balanced (JSCore.fraction d q) (JSCore.classes f))
    {p : Bool → ℝ} (hp : Law p) {B : ℝ} (hB : 0 ≤ B)
    (H : ∀ i j : Fin q, j ≠ i →
      (∑ C ∈ assignments d f w, JSTail.mass (iid118 p)
        (fun g => JSTail.classBad d i j (JSCore.fraction d q)
          (rowLaw d f w i) (rowWord f i C g))) ≤ B) :
    (∑ g, iid118 p g * riskMass d f w g) ≤ (q:ℝ)^2 * B := by
  rw [risk_commute]
  refine le_trans (sum_le_sum (fun C hC => union_detects hd hz hn hb hC hp)) ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => B) ?_) ?_
  · rintro ⟨i,j⟩ _
    by_cases he : j = i
    · simpa [detects,JSTail.mass,he] using hB
    refine le_trans ?_ (H i j he)
    apply sum_le_sum
    intro C _
    have eq : detects d f w (i,j) C = fun g => JSTail.classBad d i j (JSCore.fraction d q)
        (rowLaw d f w i) (rowWord f i C g) := by
      funext g
      simp [detects,he]
    rw [eq]
  simp [Label,sq]

end PaperB.Overlap107.Peel
#print axioms PaperB.Overlap107.Peel.union_rows
