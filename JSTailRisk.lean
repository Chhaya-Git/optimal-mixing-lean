module
public import JSTail

@[expose] public section

/-! A direct risk estimate. Weight a vertex by the exponential of its
number of stubs aimed at one target class. Missing another colour then
costs the same exponential factor as before, up to the increase in the
total weight of one stub. This needs no union bound over vertex sets. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107.JSTail
open Real Finset JSCore
set_option maxHeartbeats 1350000

variable {A V : Type} [Fintype A] [Fintype V] {q d : ℕ} {a : ℝ}
theorem union_nn {p : A → ℝ} (h : ∀ x, 0 ≤ p x) (E : V → A → Prop) :
    mass p (fun x => ∃ i, E i x) ≤ ∑ i, mass p (E i) := by
  unfold mass
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i x => if E i x then p x else 0)]
  refine sum_le_sum fun x _ => ?_
  have hn (i : V) (_ : i ∈ univ) : 0 ≤ if E i x then p x else 0 :=
    ite_nonneg (h x) le_rfl
  split
  · rename_i he
    obtain ⟨i,hi⟩ := he
    simpa only [ite_eq_left hi] using single_le_sum hn (mem_univ i)
  exact sum_nonneg hn

theorem missing_raw [DecidableEq V] {p : A → ℝ}  (b : A) :
    mass (iid118 (V:=V) p) (fun w => ∀ v, w v ≠ b) = (((∑ x, p x)-p b))^(Fintype.card V) := by
  let f := fun x => if x ≠ b then p x else 0
  have hf : (∑ x, f x) = ((∑ x, p x)-p b) := by
    have he : (∑ x, f x) + p b = ∑ x, p x := by
      rw [←add_sum_erase _ f (mem_univ b),
        ←add_sum_erase _ p (mem_univ b)]
      rw [show f b = 0 by simp [f],zero_add,add_comm]
      refine congrArg (p b + ·) (sum_congr rfl fun x hx => ?_)
      exact ite_eq_left (mem_erase.mp hx).1
    linarith
  unfold mass
  have hw (w : V → A) :
      (@ite ℝ (∀ v, w v ≠ b) (Classical.propDecidable _) (iid118 p w) 0) = ∏ v, f (w v) := by
    by_cases h' : ∀ v, w v ≠ b
    · rw [ite_eq_left h']
      exact prod_congr rfl fun v _ => (ite_eq_left (h' v)).symm
    rw [ite_eq_right h']
    push Not at h'
    obtain ⟨v,hv⟩ := h'
    exact (prod_eq_zero (mem_univ v) (show f (w v) = 0 by simp [f,hv])).symm
  refine Eq.trans (sum_congr rfl fun w _ => hw w) ?_
  rw [←Fintype.prod_sum (fun _ : V => f)]
  simp only [hf,prod_const,card_univ]

def target (j : Fin q) (b : Fin q × Bool) : Prop := b.1 = j

def load (j : Fin q) (w : Word q d) : ℝ := count (target j) w

def risk (i j : Fin q) (w : Word q d) : ℝ :=
  if vulnerable i w then load j w else 0

def weight (j : Fin q) (s : ℝ) (μ : Fin q × Bool → ℝ) (b : Fin q × Bool) :=
  μ b * exp (s * if target j b then 1 else 0)

theorem weight_iid (j : Fin q) (s : ℝ) (μ : Fin q × Bool → ℝ) (w : Word q d) :
    iid118 (weight j s μ) w = iid118 μ w * exp (s * load j w) := by
  rw [load,count_sum,mul_sum,exp_sum]
  unfold iid118 weight
  rw [prod_mul_distrib]

theorem target_mass (a : ℝ) (j : Fin q) (p : Fin q → ℝ) :
    mass (marked a p) (target j) = p j := by
  rw [mass,Fintype.sum_prod_type]
  rw [sum_eq_single j]
  · simp [target,marked]
    ring
  · intro k _ hk
    simp [target,hk]
  simp

variable {p : Fin q → ℝ} {i j : Fin q}
theorem late_lower (hd : 0 < d) (hz : coreZone150 d q)
    (hf : poolFloor d i p) {k : Fin q} (hk : k ≠ i) :
    log (d:ℝ)+tilt d q ≤ d * marked (fraction d q) p (k,false) := by
  obtain ⟨_,hu,_,he⟩ := parameters hd hz
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hz.1; omega)
  have hd' : 0 < (d:ℝ) := by positivity
  let u := marked (fraction d q) p (k,false)
  have h₁ : (q:ℝ)*u ≥ 1 - 4*fraction d q := by
    have h := mul_le_mul_of_nonneg_right (hf k hk) (sub_nonneg.mpr hu)
    change 1 - 4*fraction d q ≤ (q:ℝ)*(p k * (1-3*fraction d q))
    nlinarith only [h,sq_nonneg (fraction d q)]
  have hm := mul_le_mul_of_nonneg_left h₁ (div_pos hd' hq).le
  rw [show (d:ℝ)/q*((q:ℝ)*u)=d*u by field_simp] at hm
  have id : fraction d q * ((d:ℝ)/q) = tilt d q := by unfold tilt; ring
  change log (d:ℝ)+tilt d q ≤ d*u
  linarith only [hm,he,id]

theorem risk_word (hd : 0 < d) (hz : coreZone150 d q) (hp : Law p)
    (hf : poolFloor d i p) {s : ℝ} (hs : 0 ≤ s)
    (hc : (d:ℝ)*(p j*(exp s-1)) ≤ tilt d q/2) :
    mass (iid118 (V:=Fin d) (weight j s (marked (fraction d q) p))) (vulnerable i)
      ≤ fraction d q / 2 := by
  let μ := marked (fraction d q) p
  let ν := weight j s μ
  have hμ : Law μ := marked_class hd hz hp
  have hν (b) : 0 ≤ ν b := mul_nonneg (hμ.nn b) (exp_pos _).le
  have htot : ∑ b, ν b = 1 + p j * (exp s - 1) := by
    exact (indicator_mgf hμ (target j) s).trans (by rw [show mass μ (target j) = p j from target_mass _ _ _])
  let E := fun k (w : Word q d) => k ≠ i ∧ ∀ b, w b ≠ (k,false)
  have hw (w : Word q d) : 0 ≤ iid118 ν w := prod_nonneg fun _ _ => hν _
  apply (union_nn hw E).trans
  let y := exp (-(log (d:ℝ)+tilt d q/2))
  have hy (k : Fin q) : mass (iid118 ν) (E k) ≤ y := by
    by_cases he : k = i
    · simpa [mass,E,he,y] using (exp_pos (-(log (d:ℝ)+tilt d q/2))).le
    have H : E k = fun w => ∀ b, w b ≠ (k,false) := by funext w; simp [E,he]
    rw [H,missing_raw,Fintype.card_fin]
    let b := (k,false)
    have h₁ : μ b ≤ ν b := le_mul_of_one_le_right (hμ.nn b)
      (one_le_exp_iff.mpr (mul_nonneg hs (ite_nonneg zero_le_one le_rfl)))
    have h₂ : 0 ≤ ∑ x, ν x - ν b := sub_nonneg.mpr (single_le_sum (fun x _ => hν x) (mem_univ b))
    apply le_trans (pow_le_pow_left₀ h₂
      (show (∑ x, ν x) - ν b ≤ exp (p j * (exp s-1)-ν b) by
        rw [htot]; linarith only [add_one_le_exp (p j * (exp s-1)-ν b)]) d)
    unfold y
    rw [←exp_nat_mul,exp_le_exp]
    have h₃ : log (d:ℝ)+tilt d q ≤ d * ν b :=
      (late_lower hd hz hf he).trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
    linarith only [hc,h₃]
  refine (sum_le_sum fun k _ => hy k).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by have := hz.1; omega)
  have ht := (parameters hd hz).2.2.1
  have hd' : 0 < (d:ℝ) := by positivity
  have hb : (q:ℝ)/d ≤ fraction d q / 2 := by
    have hh := (le_div_iff₀ hq).mp ht
    rw [div_le_iff₀ hd']
    linarith only [hh]
  unfold y
  rw [neg_add,exp_add,exp_neg,exp_log hd',←mul_assoc,←div_eq_mul_inv]
  exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith))).trans hb

end PaperB.Overlap107.JSTail
#print axioms PaperB.Overlap107.JSTail.union_nn
#print axioms PaperB.Overlap107.JSTail.missing_raw
#print axioms PaperB.Overlap107.JSTail.weight_iid
#print axioms PaperB.Overlap107.JSTail.target_mass
#print axioms PaperB.Overlap107.JSTail.late_lower
#print axioms PaperB.Overlap107.JSTail.risk_word
