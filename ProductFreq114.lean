module
public import Types114

@[expose] public section

/-! Relabel both coordinates of a pair word, fixing the two excluded
names. The common letter frequency is forced by normalization. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1500000
variable {q d : ℕ}

theorem balanced_flat114 (hq : 3 ≤ q) : Balanced (flat114 q) := by
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have he : (q:ℝ) * (1/(q:ℝ)^2) = 1/(q:ℝ) := by field_simp
  refine ⟨hq,fun _ _ => by unfold flat114; positivity,fun _ => ?_,fun _ => ?_⟩ <;>
    simpa only [flat114,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using he

theorem product_support114 (a : Cell q) (z : Fin d → Cell q)
    (hz : 0 < productWord114 d a z) : valid a z := by
  by_contra h
  simp [productWord114,h] at hz

private theorem covers_relabel (σ : Equiv.Perm (Fin q)) (i : Fin q) (hi : σ i = i)
    (z : Fin d → Fin q) :
    (∀ k ≠ i, ∃ n, σ (z n) = k) ↔ (∀ k ≠ i, ∃ n, z n = k) := by
  constructor
  · intro h k hk
    obtain ⟨n,hn⟩ := h (σ k) (fun he => hk (σ.injective (he.trans hi.symm)))
    exact ⟨n,σ.injective hn⟩
  intro h k hk
  obtain ⟨n,hn⟩ := h (σ.symm k) (fun he => hk
    ((σ.apply_symm_apply k).symm.trans ((congrArg σ he).trans hi)))
  exact ⟨n,(congrArg σ hn).trans (σ.apply_symm_apply k)⟩

theorem product_symm114 (d : ℕ) {a b c : Cell q} (hb : compat a b) (hc : compat a c) :
    freq (productWord114 d a) b = freq (productWord114 d a) c := by
  let σ := Equiv.swap b.1 c.1
  let τ := Equiv.swap b.2 c.2
  have hi : σ a.1 = a.1 := Equiv.swap_apply_of_ne_of_ne hb.1.symm hc.1.symm
  have hj : τ a.2 = a.2 := Equiv.swap_apply_of_ne_of_ne hb.2.symm hc.2.symm
  let f := Equiv.prodCongr σ τ
  have hbc : f b = c := Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_left _ _)
  let e : Equiv.Perm (Fin d → Cell q) := Equiv.arrowCongr (Equiv.refl _) f
  have hcom (y : Cell q) : compat a (f y) ↔ compat a y := by
    change (σ y.1 ≠ a.1 ∧ τ y.2 ≠ a.2) ↔ (y.1 ≠ a.1 ∧ y.2 ≠ a.2)
    rw [←hi,←hj,σ.injective.ne_iff,τ.injective.ne_iff,hi,hj]
  unfold freq
  refine congrArg (fun x : ℝ => x / d) (Fintype.sum_equiv e _ _ (fun z => ?_))
  have hv : valid a (e z) ↔ valid a z :=
    and_congr (forall_congr' fun n => hcom (z n)) (and_congr
      (covers_relabel σ _ hi (fun n => (z n).1)) (covers_relabel τ _ hj (fun n => (z n).2)))
  refine sum_congr rfl fun n _ => ?_
  have hn : e z n = c ↔ z n = b := by rw [←hbc]; exact f.injective.eq_iff
  by_cases h : z n = b <;> by_cases h' : valid a z <;>
    simp only [productWord114,hv,hn,h,h',ite_true,ite_false]

theorem product_freq_of_law114 (hq : 3 ≤ q) (hd : 0 < d) (a : Cell q)
    (hp : Law (productWord114 d a)) (b : Cell q) :
    freq (productWord114 d a) b = if compat a b then 1/((q:ℝ)-1)^2 else 0 := by
  have hx := balanced_flat114 hq
  have hf := freq_law hp hd
  have hr := ref_law hx a
  have hz (c : Cell q) (h : ¬ compat a c) : freq (productWord114 d a) c = 0 := by
    refine (hf.nn c).eq_or_lt.elim Eq.symm (fun h' => ?_)
    obtain ⟨z,ht,n,hn⟩ := freq_witness h'
    exact (h (hn ▸ (product_support114 a z ht).1 n)).elim
  by_cases hb : compat a b
  · rw [ite_eq_left hb,← uniform_ref108 hx (fun _ _ => rfl) hb]
    calc
      _ = freq (productWord114 d a) b * ∑ c, ref (flat114 q) a c := by rw [hr.total,mul_one]
      _ = ref (flat114 q) a b * ∑ c, freq (productWord114 d a) c := by
        rw [mul_sum,mul_sum]
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : compat a c
        · rw [product_symm114 d hb hc,uniform_ref108 hx (fun _ _ => rfl) hb,
            uniform_ref108 hx (fun _ _ => rfl) hc,mul_comm]
        rw [hz c hc,ref,ite_eq_right hc,mul_zero,mul_zero]
      _ = _ := by rw [hf.total,mul_one]
  rw [ite_eq_right hb,hz b hb]

end PaperB.Overlap107
#print axioms PaperB.Overlap107.balanced_flat114
#print axioms PaperB.Overlap107.product_symm114
#print axioms PaperB.Overlap107.product_freq_of_law114
