module
public import Draw84

@[expose] public section

/-! Two finite comparisons for the probability that all names appear. -/
noncomputable section
namespace PaperB.Draw84

@[simp] theorem cover_empty (x : ℝ) (d : ℕ) : cover x d 0 = 1 := by
  cases d <;> simp [cover]

theorem cover_nonneg {x : ℝ} (hx : 0 ≤ x) (d m : ℕ) (hm : m*x ≤ 1) :
    0 ≤ cover x d m := by
  induction d generalizing m with
  | zero => simp [cover]; split <;> norm_num
  | succ d ih =>
    cases m with
    | zero => simp
    | succ m =>
      push_cast at hm
      rw [cover]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hm) (ih _ (by push_cast; exact hm)))
        (mul_nonneg (by positivity) (ih m (by nlinarith)))

/-- Hitting the first m names but missing the next is at least as likely
as under independence of those two events. -/
theorem miss_next {x : ℝ} (hx : 0 ≤ x) (d m : ℕ) (hm : (m+1:ℝ)*x ≤ 1) :
    (1-x)^d * cover x d m ≤ cover x d m - cover x d (m+1) := by
  have hx1 : 0 ≤ 1-x := by nlinarith [(show (0:ℝ) ≤ m by positivity)]
  induction d generalizing m with
  | zero => simp [cover]
  | succ d ih =>
    cases m with
    | zero =>
      simp only [cover_empty, mul_one]
      rw [cover, cover_empty, pow_succ]
      have h := ih 0 (by simpa using sub_nonneg.mp hx1)
      simp only [cover_empty, mul_one] at h
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right h hx1]
    | succ m =>
      push_cast at hm
      have hm' : ((m:ℝ)+1)*x ≤ 1 := by nlinarith
      have h₁ := ih (m+1) (by push_cast; exact hm)
      have h₀ := ih m hm'
      have ht : cover x d (m+1) ≤ cover x (d+1) (m+1) := by
        rw [cover]
        have hy := (mul_nonneg (pow_nonneg hx1 d)
          (cover_nonneg hx d m (by nlinarith))).trans h₀
        nlinarith [mul_nonneg (show 0 ≤ ((m:ℝ)+1)*x by positivity) hy]
      calc
        _ ≤ (1-x)^d * (cover x (d+1) (m+1) - x*cover x d (m+1)) := by
          rw [pow_succ, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left ht hx])
            (pow_nonneg hx1 d)
        _ = (1-((m:ℝ)+1+1)*x)*((1-x)^d*cover x d (m+1)) +
              ((m:ℝ)+1)*x*((1-x)^d*cover x d m) := by rw [cover]; ring
        _ ≤ (1-((m:ℝ)+1+1)*x)*(cover x d (m+1) - cover x d (m+1+1)) +
              ((m:ℝ)+1)*x*(cover x d m - cover x d (m+1)) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ (by linarith))
                     (mul_le_mul_of_nonneg_left h₀ (by positivity))
        _ = _ := by simp only [cover, Nat.cast_add, Nat.cast_one]; ring

theorem p_step {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    p d k ≤ (1-(1-1/(k:ℝ))^d)*p (d+1) k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  unfold p
  push_cast
  have ht : ((m:ℝ)+1)*(1/((m:ℝ)+1)) = 1 := by field_simp
  have h := miss_next (x := 1/((m:ℝ)+1)) (by positivity) d m ht.le
  rw [cover, ht, sub_self, zero_mul, one_mul, zero_add]
  linarith

/-- Of t+j draws, j are ordinary and t may be erased independently. -/
def thin (δ : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => f j
  | t+1, j => (1-δ)*thin δ f t (j+1) + δ*thin δ f t j

theorem thin_succ (δ x : ℝ) (t j m : ℕ) :
    thin δ (fun i => cover x i (m+1)) t (j+1) =
      (1-((m:ℝ)+1)*x)*thin δ (fun i => cover x i (m+1)) t j +
      ((m:ℝ)+1)*x*thin δ (fun i => cover x i m) t j := by
  induction t generalizing j with
  | zero => simp only [thin, cover]
  | succ t ih =>
    simp only [thin]
    rw [ih (j+1)]
    linear_combination δ * ih j

theorem thin_cover (δ x : ℝ) (t m : ℕ) :
    thin δ (fun i => cover x i m) t 0 = cover ((1-δ)*x) t m := by
  induction t generalizing m with
  | zero => simp [thin,cover]
  | succ t ih =>
    cases m with
    | zero =>
      have h (r j : ℕ) : thin δ (fun i => cover x i 0) r j = 1 := by
        induction r generalizing j with
        | zero => simp [thin]
        | succ r hr => rw [thin, hr, hr]; ring
      exact (h _ _).trans (cover_empty _ _).symm
    | succ m =>
      rw [thin, thin_succ, ih, ih, cover]
      ring

theorem thin_bound (δ a : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (ha : a ≤ 1)
    (f : ℕ → ℝ) (d : ℕ) (hf : ∀ i < d, f i ≤ (1-a)*f (i+1))
    (t j : ℕ) (ht : t+j ≤ d) :
    thin δ f t j ≤ (1-δ*a)^t * f (t+j) := by
  induction t generalizing j with
  | zero => simp [thin]
  | succ t ih =>
    rw [thin, pow_succ, show t+1+j=t+j+1 by omega]
    calc
      _ ≤ (1-δ)*((1-δ*a)^t*f (t+(j+1))) + δ*((1-δ*a)^t*f (t+j)) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih _ (by omega)) (by linarith))
          (mul_le_mul_of_nonneg_left (ih _ (by omega)) hδ)
      _ ≤ _ := by
        rw [← Nat.add_assoc]
        have h : 0 ≤ 1-δ*a := by nlinarith
        have h' := mul_le_mul_of_nonneg_left (hf (t+j) (by omega))
          (mul_nonneg hδ (pow_nonneg h t))
        linarith

theorem p_extra {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    p d (k+1) ≤ (1-(1-1/(k:ℝ))^d / ((k:ℝ)+1))^d * p d k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let δ := 1/((k:ℝ)+1)
  let x := 1/(k:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := (div_le_one (by linarith : (0:ℝ) < k)).mpr hk'
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := (div_le_one (by positivity : (0:ℝ) < k+1)).mpr (by linarith)
  have hδx : (1-δ)*x = δ := by
    unfold x δ
    field_simp
    ring
  have h1 : ((k:ℝ)+1)*δ = 1 := by unfold δ; field_simp
  have h2 := miss_next hδ d k h1.le
  have h3 := mul_nonneg (pow_nonneg (sub_nonneg.mpr hδ') d)
    (cover_nonneg hδ d k (by nlinarith))
  have h4 : p d (k+1) ≤ cover δ d k := by
    unfold p
    push_cast
    exact sub_nonneg.mp (h3.trans h2)
  apply h4.trans
  have hf (i : ℕ) (hi : i < d) : p i k ≤ (1-(1-x)^d) * p (i+1) k := by
    apply (p_step hk i).trans
    apply mul_le_mul_of_nonneg_right
    · exact sub_le_sub_left
        (pow_le_pow_of_le_one (by linarith : 0 ≤ 1-x) (by linarith) hi.le) _
    · exact cover_nonneg hx _ _ (by unfold x; field_simp; exact le_rfl)
  have hb := thin_bound δ ((1-x)^d) hδ hδ'
    (pow_le_one₀ (by linarith) (by linarith)) (fun i => p i k) d hf d 0 (by omega)
  change thin δ (fun i => cover x i k) d 0 ≤ _ at hb
  rw [thin_cover,hδx,Nat.add_zero] at hb
  convert hb using 1
  unfold δ x
  ring

end PaperB.Draw84
#print axioms PaperB.Draw84.p_step
#print axioms PaperB.Draw84.p_extra
