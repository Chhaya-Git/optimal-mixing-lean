module
public import SignedKernel101
public import Cost100
public import Osc100

@[expose] public section

noncomputable section
open scoped Classical
namespace PaperB.Redraw93.Signed101
open Finset Independent44 Rare44 Redraw48
set_option maxHeartbeats 1600000

variable {V C : Type*} [Fintype V] [Fintype C]
    {G : Network V} {U : Finset V} {σ : G.State C} {x : V}
    {a : ↥(Pins50.lists G U σ x)} {s t : Space G U σ x a}

abbrev Test (V C : Type*) :=
  (V → Finset (Option C)) → (V → Option C) → V → Prop

def obs (P : Test V C) (v : V) (s : Space G U σ x a) :=
  ind (P (masks s) (colour s) v)

theorem obs_range (P : Test V C) (v : V) (s : Space G U σ x a) :
    0 ≤ obs P v s ∧ obs P v s ≤ 1 := by
  unfold obs ind
  split <;> norm_num

def relative (r z : ℝ) := (r-z)^2 / (r+z)

theorem rel_nn {r z : ℝ} (hr : 0 ≤ r) (hz : 0 ≤ z) : 0 ≤ relative r z :=
  div_nonneg (sq_nonneg _) (add_nonneg hr hz)

theorem active_all (s : Space G U σ x a) : active (colour s) none = univ := by
  ext y
  exact iff_of_true (mem_active.mpr (nonblank s y)) (mem_univ y)

theorem prediction (Q : Family G C) (J : Finset V) (hi : Indep G J)
    (P : Test V C) (v : V) (s : Space G U σ x a) :
    ∑ t, kernel Q J s t * obs P v t =
      average ((Q (masks s)).draw (colour s)) (fun z => ind (P (masks s) z v))
        (sites G none (masks s) J (colour s)).toList (colour s) := by
  rw [← kernel_sum Q J hi s (fun z => ind (P (masks s) z v))]
  apply sum_congr rfl
  intro t _
  rcases (kernel_nn Q J s t).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  rw [obs,(kernel_fixed Q J h).masks_eq]

theorem cut_indep {J : Finset V} (hi : Indep G J) (U : Finset V) (x : V) :
    Indep (Pins50.free G U) (J.erase x) :=
  fun _ hy _ hz hw => hi _ (mem_of_mem_erase hy) _ (Pins50.sub G U _ hz)
    (mem_of_mem_erase hw)

theorem charge (Q : Family G C) (J : V → Finset V) (hi : ∀ v, Indep G (J v))
    {b e : ℝ} (hb : ∀ y, ((univ.filter fun v => y ∈ J v).card:ℝ) ≤ b)
    (P : Test V C) (he : 0 ≤ e) (D : V → Finset V)
    (hd : ∀ v, 2*((D v).card:ℝ) ≤ e)
    (hlocal : ∀ v (s t : Space G U σ x a), 0 < kernel Q (J v) s t →
      ∀ i ∉ D v, obs P i s = obs P i t ∧
       ∑ u, kernel Q (J i) s u * obs P i u = ∑ u, kernel Q (J i) t u * obs P i u)
    (F : Space G U σ x a → ℝ) :
    ∑ s, F s ^ 2 * relative (seen100 (obs P) s)
      (predicted100 (fun v => kernel Q (J v)) (obs P) s) ≤
      8 * b * CostU50.cost x F + e * normSq F := by
  let K := fun v => (kernel Q (J v) : Space G U σ x a → Space G U σ x a → ℝ)
  have hr (v : V) (s : Space G U σ x a) : ∑ t, K v s t = 1 :=
    kernel_row Q (J v) (hi v) s
  have hn (v : V) (s t : Space G U σ x a) : 0 ≤ K v s t := kernel_nn Q (J v) s t
  have hb' (y : V) : ((univ.filter fun v => y ∈ (J v).erase x).card:ℝ) ≤ b := by
    refine le_trans ?_ (hb y)
    exact Nat.cast_le.mpr (card_le_card (fun _ h => mem_filter.mpr ⟨mem_univ _,mem_of_mem_erase (mem_filter.mp h).2⟩))
  simp only [relative, ← mul_div_assoc]
  exact pairs100_cost K (obs P) hn hr (fun v => kernel_symm Q (J v) (hi v))
    (fun v => (J v).erase x) (fun v => cut_indep (hi v) U x)
    (fun _ => notMem_erase _ _) hb' (fun v _ _ h => kernel_off Q (J v) h)
    (obs_range P) he (fun v s t h =>
      (osc100 K (obs P) hn hr (obs_range P) (D v) s t (hlocal v s t h)).trans (hd v)) F

end PaperB.Redraw93.Signed101
#print axioms PaperB.Redraw93.Signed101.prediction
#print axioms PaperB.Redraw93.Signed101.charge
