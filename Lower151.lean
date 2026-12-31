module
public import Memory151
public import Geo151
public import GeoAge151
public import Error151

@[expose] public section

/-! Finite worst-start TV obstruction for a regular graph, for every feasible palette. The bound uses the actual per-step influence estimate and can also use any uniform lower bound on list sizes. -/
noncomputable section
open scoped Classical
namespace PaperB.Overlap107
open Real Finset
set_option maxHeartbeats 1900000

open Flags
variable {V : Type} [Fintype V] {G : Network V} {q k : ℕ}
open Filter
variable {d : ℕ}

def increase151 (d q : ℕ) : ℕ := if 2*d ≤ q then 0 else d-1

theorem speed151 (hn : 1 < Fintype.card V) (hr : ∀ x, (G.nb x).card = d)
    (hq : 2 ≤ q) (he : Nonempty (G.State (Fin q)))
    (hk : (k:ℝ) ≤ (Fintype.card V:ℝ) *
      (log (Fintype.card V) - log (32 * log (Fintype.card V)) - 2) /
        (2*((increase151 d q:ℝ)+1))) : far151 G q k := by
  have hb := age_near151 hn hk
  rw [mul_assoc] at hb
  exact memory_test151 hn hq he hb (fun _ hf => sharp_spread151 (by omega) hr hf k)

theorem geo_lower151 (hn : 1 < Fintype.card V) (hr : ∀ x, (G.nb x).card = d)
    (hq : 2 ≤ q) (he : Nonempty (G.State (Fin q))) {m b : ℝ} (hm : 0 < m)
    (hs : ∀ (s : G.State (Fin q)) x, m ≤ ((G.legal x s).card:ℝ))
    (hb : 1 ≤ b) (hdb : (d:ℝ) ≤ (1+b)*m)
    (hk : (k:ℝ) ≤ (Fintype.card V:ℝ) *
      (log (Fintype.card V) + log b - log 32 - 1/16)/(2*(b+1))) : far151 G q k := by
  have hp : 0 < Fintype.card V := by omega
  have hb' : 0 < b := zero_lt_one.trans_le hb
  exact memory_test151 hn hq he (geo_age_sharp151 hn hb hk)
    (fun _ hf => geo151 hp hb' (list_expand151 hp hr hm hs hb'.le hdb hf) k)

theorem lower151 (hn : 1 < Fintype.card V) (hr : ∀ x, (G.nb x).card = d)
    (hd : 2 ≤ d) (hq : 2 ≤ q) (he : Nonempty (G.State (Fin q)))
    (hk : (k:ℝ) ≤ (Fintype.card V:ℝ) *
      (log (Fintype.card V) + log ((d:ℝ)-1) - log 32 - 1/16)/(2*(d:ℝ))) :
    far151 G q k := by
  have h2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  apply geo_lower151 hn hr hq he (m:=1) (b:=(d:ℝ)-1) zero_lt_one _ (by linarith)
    (by linarith) (by simpa only [sub_add_cancel] using hk)
  intro s x
  exact_mod_cast (Nat.cast_pos.mp (G.size_pos x s) : 1 ≤ (G.legal x s).card)

theorem asymptotic151 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d q : ℕ, ∀ G : Network (Fin n),
      (∀ x, (G.nb x).card = d) → 2 ≤ q → feasible140 G q →
      ∀ k : ℕ, (k:ℝ) ≤ (1-ε)*n*log n/(2*((increase151 d q:ℝ)+1)) → far151 G q k := by
  filter_upwards [age_eventually151 hε,eventually_ge_atTop 2] with n hh hn
  intro d q G hr hq he k hk
  have hb := hh _ _ hk
  rw [mul_assoc] at hb
  have hs : 1 < Fintype.card (Fin n) := by simpa
  rw [← Fintype.card_fin n] at hb
  exact memory_test151 hs hq he hb
    (fun _ hf => sharp_spread151 (by simpa using (show 0 < n by omega)) hr hf k)

end PaperB.Overlap107
#print axioms PaperB.Overlap107.speed151
#print axioms PaperB.Overlap107.geo_lower151
#print axioms PaperB.Overlap107.lower151
#print axioms PaperB.Overlap107.asymptotic151
