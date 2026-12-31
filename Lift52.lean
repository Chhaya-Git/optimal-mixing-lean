module
public import Applied51

@[expose] public section

/-! Independent alternative-colour recording for a fixed target. The source
states are ordinary proper list-colourings. On recording the new background,
the only possible changes are at current users of the target. -/
noncomputable section
open scoped Classical
open Real Finset PaperB Independent44 Rates49
namespace Lift52
set_option maxHeartbeats 1300000
variable {V C : Type*} [Fintype V] [Fintype C] {G : Network V} {L : V → Finset C}

def users (s : LState G L) (i : C) : Finset V := univ.filter fun x => s.1.val x = i

omit [Fintype C] in
lemma user (s : LState G L) (i : C) (x : V) : x ∈ users s i ↔ s.1.val x = i := by
  simp [users]

omit [Fintype C] in
lemma independent (s : LState G L) (i : C) : Indep G (users s i) := by
  intro x hx y hy h
  exact s.1.2 x y hy (((user s i x).mp hx).trans ((user s i y).mp h).symm)

def actRate (b : ℝ) (x : V) (s : LState G L) :=
  1 / max b (((act L s x).card:ℝ) - 1)

def hold (b : ℝ) (x : V) (s : LState G L) :=
  1 - (((act L s x).card:ℝ) - 1) * actRate b x s

def coin (i : C) (b : ℝ) (x : V) (s : LState G L) (a : C) : ℝ :=
  if i = a then hold b x s else actRate b x s

def frame (i : C) (s t : LState G L) := lab L (users s i) 0 t = lab L (users s i) 0 s

def kernel (i : C) (b : ℝ) (s t : LState G L) :=
  if frame i s t then ∏ x ∈ users s i, coin i b x s (t.1.val x) else 0

omit [Fintype C] in
lemma active (s : LState G L) (x : V) : eff L 0 s x = act L s x := by
  simp [eff,skip]

lemma frame_iff (i : C) (s t : LState G L) : frame i s t ↔
    ∀ x ∉ users s i, t.1.val x = s.1.val x := by
  rw [frame,lab_eq_iff L (independent s i)]
  refine ⟨And.left,fun h => ⟨h,fun y hy => ?_⟩⟩
  rw [active,← act_congr L (independent s i) hy h]
  exact mem_act_self L t y

omit [Fintype C] in
lemma kernel_nn (i : C) {b : ℝ} (hb : 0 < b) (s t : LState G L) :
    0 ≤ kernel i b s t := by
  unfold kernel
  refine ite_nonneg (prod_nonneg fun x _ => ?_) le_rfl
  have hp : 0 < max b (((act L s x).card:ℝ) - 1) := lt_of_lt_of_le hb (le_max_left _ _)
  unfold coin hold actRate
  refine ite_nonneg (sub_nonneg.mpr ?_) (by positivity)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hp,one_mul]
  exact le_max_right _ _

lemma normal (b : ℝ) (s : LState G L) (i : C) (x : V) (h : x ∈ users s i) :
    ∑ a ∈ eff L 0 s x, coin i b x s a = 1 := by
  have hi : i ∈ act L s x := (user s i x).mp h ▸ mem_act_self L s x
  rw [active]
  have eq (a : C) : coin i b x s a = actRate b x s +
        (if i = a then hold b x s - actRate b x s else 0) := by
    by_cases h' : i = a <;> simp [coin,h']
  simp_rw [eq]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,ite_eq_left hi]
  unfold hold
  ring

theorem stochastic (i : C) (b : ℝ) (s : LState G L) : ∑ t, kernel i b s t = 1 := by
  let A := users s i
  let g := fun t : LState G L => ∏ x ∈ A, coin i b x s (t.1.val x)
  let h := fun (x : ↥A) (a : ↥(eff L 0 s x.1)) => coin i b x.1 s a.1
  let e := fibreEquiv L 0 (independent s i) s
  have hg (t : {t : LState G L // lab L A 0 t = lab L A 0 s}) :
      g t.1 = ∏ x : ↥A, h x ((e t) x) := by
    unfold g
    rw [prod_subtype (p := fun x => x ∈ A) A (fun x => Iff.rfl)]
    rfl
  have hn (x : ↥A) : ∑ a, h x a = 1 := by
    have k := normal b s i x.1 x.2
    rw [sum_subtype (p := fun a => a ∈ eff L 0 s x.1) _ (fun a => Iff.rfl)] at k
    exact k
  calc
    _ = ∑ t : {t : LState G L // lab L A 0 t = lab L A 0 s}, g t.1 := by
      trans ∑ t, if lab L A 0 t = lab L A 0 s then g t else 0
      · exact sum_congr rfl fun t _ => by
          unfold kernel frame g A
          split_ifs <;> rfl
      rw [← sum_filter (fun t => lab L A 0 t = lab L A 0 s) g, sum_subtype (p := fun t => lab L A 0 t = lab L A 0 s) _
        (fun t => by simp [A])]
    _ = ∑ f : (∀ x : ↥A, ↥(eff L 0 s x.1)), ∏ x, h x (f x) := by
      exact Fintype.sum_equiv e _ _ hg
    _ = 1 := by rw [← Fintype.prod_sum]; exact prod_eq_one fun x _ => hn x

end Lift52
#print axioms Lift52.stochastic
