module
public import ReciprocalG50

@[expose] public section

/-! Uniform cost of any one transfer, ordinary or marked. The
error per transfer is at most 2/ℓ of the total move energy. -/
noncomputable section
open scoped Classical
open Finset Real PaperB Frame45 Independent44 Rare44 Redraw48
open AtomBudget50 Long50 Incoming50 ObserveU50
open SparseS50 SelectS50 RowS50
open Draw44 (expect)
namespace ChargeG50
set_option maxHeartbeats 2000000
variable {V C : Type*} [Fintype V] [Fintype C] {G A : Network V} {L : V → Finset C}
    {x y : V} {ℓ K R P B : ℝ}

open Moves49
variable {u κ δ : ℝ}

lemma unmarked (hl : 10^36 ≤ ℓ) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (x : V) (J U : LState G L → Prop)
    (ht : ∀ F, tau V ℓ * part F (fun s => ¬U s) ≤
      tau V ℓ * (part F (fun s => ¬J s) + normSq F/ℓ) + 4*exp ℓ * CostU50.cost x F) :
    mass (fun s => ¬U s) ≤ mass (fun s => ¬J s) + (Fintype.card (LState G L):ℝ)/ℓ := by
  obtain ⟨ha,ha',_⟩ := MarginS50.values hl hn
  have h := ht (fun _ => 1)
  rw [CostU50.constant,mul_zero,add_zero] at h
  have hp := le_of_mul_le_mul_left h (ha.trans_le ha')
  simpa only [part,one_pow,one_mul,normSq,sum_const,card_univ,nsmul_eq_mul,mul_one,mass] using hp

abbrev family (G : Network V) (L : V → Finset C) :=
  ∀ (x : V) (i : ↥(L x)), Env G L x i → Prop

def lost (u : ℝ) (f : LState G L → ℝ) (J : family G L) :=
  ∑ x, ∑ i : ↥(L x), part (Rates49.field (x:=x) (i:=i) u f) (fun s => ¬J x i s)

lemma aggregate (hu : 1 ≤ u) (f : LState G L → ℝ) (J U : family G L)
    (ht : ∀ x i F, tau V ℓ * part F (fun s => ¬U x i s) ≤
      tau V ℓ * (part F (fun s => ¬J x i s) + normSq F/ℓ) + 4*exp ℓ * CostU50.cost x F) :
    tau V ℓ * lost u f U ≤ tau V ℓ * (lost u f J + Rates49.energy u f/ℓ) +
      4 * exp ℓ * (2*u * Derivative49.form u f (fun _ _ => 1)) := by
  have hh := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun i _ =>
    (ht x i (Rates49.field u f)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (CostU50.field hu (Rates49.field (x:=x) (i:=i) u f)) (by positivity)))
  simp only [sum_add_distrib,← mul_sum,← sum_div,Rates49.total] at hh
  simp only [Derivative49.form,one_mul]
  exact hh

theorem marked (H : Frame G L ℓ K) (hn : exp ℓ ^ 6 ≤ Fintype.card V)
    (hκ : 10000 ≤ κ) (hk : κ ≤ ℓ) (f : LState G L → ℝ)
    (hδ : δ ≤ Allowance50.cutoff (Fintype.card V) (exp ℓ) ℓ)
    (hm : Forms50.second (κ*ℓ) f ≤ δ * Rates49.energy (κ*ℓ) f)
    (J U : family G L)
    (ht : ∀ x i F, tau V ℓ * part F (fun s => ¬U x i s) ≤
      tau V ℓ * (part F (fun s => ¬J x i s) + normSq F/ℓ) + 4*exp ℓ * CostU50.cost x F) :
    lost (κ*ℓ) f U ≤ lost (κ*ℓ) f J + 2/ℓ * Rates49.energy (κ*ℓ) f := by
  have hu := (Bound50.scale H hκ).1
  have hp : 0 ≤ κ*ℓ := by linarith only [hu]
  have hu' : κ*ℓ ≤ ℓ^2 := by simpa only [sq] using mul_le_mul_of_nonneg_right hk H.pos.le
  have ha := aggregate hu f J U ht
  have hd := Coarse50.full H hκ f
  have h' : Derivative49.form (κ*ℓ) f (fun _ _ => 1) ≤
      64 * (δ+exp ℓ) * Rates49.energy (κ*ℓ) f := by linarith only [hd,hm]
  have h1 := mul_le_mul_of_nonneg_left h'
    (show 0 ≤ 4*exp ℓ*(2*(κ*ℓ)) by positivity)
  obtain ⟨h3,h4,_⟩ := MarginS50.values H.min hn
  have h5 := MarginB50.price H.min hn hp hu' hδ
  have h6 : 4 * exp ℓ * (2*(κ*ℓ) * (64 * (δ+exp ℓ))) ≤ tau V ℓ / ℓ := by
    have h7 := h5.trans (div_le_div_of_nonneg_right h4 H.pos.le)
    have h8 : 0 ≤ tau V ℓ / ℓ := div_nonneg (h3.le.trans h4) H.pos.le
    linarith only [h7,h8]
  have h2 := mul_le_mul_of_nonneg_right h6 (Graph49.energy_nn (κ*ℓ) f)
  apply le_of_mul_le_mul_left _ (h3.trans_le h4)
  rw [div_mul_eq_mul_div,mul_div_assoc] at h2
  rw [div_mul_eq_mul_div,mul_div_assoc]
  linarith only [ha,h1,h2]

end ChargeG50
#print axioms ChargeG50.unmarked
#print axioms ChargeG50.marked
