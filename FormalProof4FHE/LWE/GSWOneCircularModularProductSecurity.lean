import FormalProof4FHE.LWE.GSWOneCircularModularProductCorrection

/-! # Combining both kinds of quadratic corrections on the same input -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ModularProduct
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)

open VectorOnly (useRange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWQuadraticPreimageGSW
open PhaseContinuity (Near stable)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Correction (multiply mulCost)

open ExactColumns (clean evaluate)

/-! ## The remaining error on a corrected batch -/

section

variable (m : DimFamily) (k : ℕ) {c : ℕ}
local notation "idx" => atRoot k
local notation "Ks" => Bits (m.len k)
local notation "Tr" => NativeTriangle.Table m k
local notation "coin" => Associated.Coins m k

local notation "low" s:arg r:arg => Associated.build m k s false r
local notation "Bodies" => TableSeed.Errors m k
local notation "phase" s:arg t:arg => TableShift.phase s t

local notation "pairs" => Nat.choose (m.len k) 2

local notation "forms" => Fin (Nat.choose (m.len k) 2) →
  Fin (Nat.choose (m.len k) 2) × Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))
local notation "B" => narrowPrecision (atRoot k)
local notation "d" => DimFamily.len m k

local notation "Sel" => Fin c → Option (Fin (Nat.choose (m.len k) 2))

local notation "Y" a:arg s:arg r:arg => clean a s (Associated.build m k s false r)
local notation "mag" x:arg => Int.natAbs (LatticeCrypto.centeredRepr x)

def goal (U : Tr → Tr) (R H : Tr → forms) (a : Sel) (s : Ks) (r : coin) : Bodies :=
  evaluate m k U H a s r - square (R (Y a s r)) (binaryEmbed s ᵥ* rows r.2)

def remnant (a : Sel) (r : coin) : Bodies :=
  fun i ↦ if ∃ l, a l = some i then 0 else Associated.fill idx pairs r.1 i

def extra (R : Tr → forms) (a : Sel) (s : Ks) (r : coin) : Bodies :=
  square (R (Y a s r)) (remnant m k a r)

theorem remaining (a : Sel) (s : Ks) (r : coin) :
    phase s (Y a s r) = remnant m k a r := by
  have he : low s r = (rows r.2, binaryEmbed s ᵥ* rows r.2 + Associated.fill idx pairs r.1) := by
    simp [Associated.build,TableSeed.table,TableSeed.entry,encode,Recycle.batch]
  funext i
  simp only [he,remnant,TableShift.phase,clean,Pi.sub_apply,Pi.add_apply]
  split <;> abel

theorem result (U : Tr → Tr) (R H : Tr → forms) (a : Sel) (s : Ks) (r : coin) :
    evaluate m k (transform U R) H a s r = goal m k U R H a s r + extra m k R a s r := by
  have he : (Y a s r).1 = rows r.2 := rfl
  simp only [ExactColumns.evaluate,goal,extra,ScaledProduct.value,formula,remaining,he]
  abel

def Limited (R : forms) (L : ℕ) (a : Sel) :=
  ∀ i j, (¬∃ l, a l = some j.1) → (¬∃ l, a l = some j.2) → mag (R i j) ≤ L

theorem bound (R : Tr → forms) (a : Sel) (s : Ks) (r : coin) (L : ℕ)
    (h : Limited m k (R (Y a s r)) L a) (i : Fin pairs) :
    mag (extra m k R a s r i) ≤ pairs^2 * (L * (B*B)) := by
  unfold extra square
  refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
  refine le_trans (b := ∑ _ : Fin pairs × Fin pairs, L * (B*B)) (Finset.sum_le_sum ?_)
    (by simp [sq])
  intro j _
  have h₀ : mag (0 : ZMod (modulus idx)) ≤ L*(B*B) := by
    simpa using (centeredRepr_natCast_natAbs_le (q := modulus idx) 0).trans (Nat.zero_le (L*(B*B)))
  unfold remnant
  split
  · simpa only [zero_mul,mul_zero] using h₀
  · rename_i ha
    split
    · simpa only [mul_zero] using h₀
    · rename_i hb
      exact (centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul (h i j ha hb)
        ((centeredRepr_mul_natAbs_le _ _).trans
          (Nat.mul_le_mul (Associated.bounded _ _) (Associated.bounded _ _))))

theorem close (U : Tr → Tr) (R H : Tr → forms) (a : Sel) (s : Ks) (r : coin) (L : ℕ)
    (h : Limited m k (R (Y a s r)) L a)
    (hr : pairs^2 * (L * (d+2*B+2)^2) ≤ 2^idx) :
    Near m k (evaluate m k (transform U R) H a s r) (goal m k U R H a s r) := by
  rw [result]
  unfold Near
  rw [add_sub_cancel_left]
  intro i
  refine (bound m k R a s r L h i).trans (le_trans ?_ hr)
  rw [← sq]
  gcongr
  omega

end

/-! ## Security of joint scaled and modular product corrections -/

section

variable (m : DimFamily) (k : ℕ) {c : ℕ}
local notation "idx" => atRoot k
local notation "Ks" => Bits (m.len k)
local notation "Tr" => NativeTriangle.Table m k
local notation "coin" => Associated.Coins m k

local notation "low" s:arg r:arg => Associated.build m k s false r

local notation "pairs" => Nat.choose (m.len k) 2

local notation "forms" => Fin (Nat.choose (m.len k) 2) →
  Fin (Nat.choose (m.len k) 2) × Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))
local notation "B" => narrowPrecision (atRoot k)
local notation "d" => DimFamily.len m k

local notation "Sel" => Fin c → Option (Fin (Nat.choose (m.len k) 2))

local notation "Y" a:arg s:arg r:arg => clean a s (Associated.build m k s false r)
local notation "mag" x:arg => Int.natAbs (LatticeCrypto.centeredRepr x)

def Accurate (R : Tr → forms) (a : Sel) (s : Ks) (r : coin) :=
  ∀ i, mag (extra m k R a s r i) ≤ 2^idx

noncomputable def charge (D : ViewObserver k) (U : Tr → Tr) (R H : Tr → forms)
    (a : Sel) (s : Ks) (r : coin) : ℝ :=
  if Accurate m k R a s r then PhaseLink.discrepancy m k D s (goal m k U R H a s r) else 0

theorem compare (hk : idx ≤ k) (D : ViewObserver k) (U : Tr → Tr) (R H : Tr → forms)
    (a : Sel) (s : Ks) (r : coin) :
    charge m k D U R H a s r ≤
      Reduction.loss (count k) (wideRadius k) (retries k) (2^cutoff k) +
        PhaseLink.discrepancy m k D s (evaluate m k (transform U R) H a s r) := by
  unfold charge
  split
  · rename_i ha
    have ht : Near m k (evaluate m k (transform U R) H a s r) (goal m k U R H a s r) := by
      rw [result]
      unfold Near
      rw [add_sub_cancel_left]
      exact ha
    have hs := stable m k hk D s _ _ ht
    rw [abs_sub_comm] at hs
    exact (abs_sub_le _ _ _).trans (add_le_add hs le_rfl)
  exact add_nonneg (by unfold Reduction.loss; positivity) (abs_nonneg _)

theorem uncharged (D : ViewObserver k) (U : Tr → Tr) (R H : Tr → forms)
    (a : Sel) (s : Ks) (r : coin) (L : ℕ) (h : Limited m k (R (Y a s r)) L a)
    (hr : pairs^2 * (L * (d+2*B+2)^2) ≤ 2^idx) :
    charge m k D U R H a s r = PhaseLink.discrepancy m k D s (goal m k U R H a s r) := by
  have ht := close m k U R H a s r L h hr
  unfold Near at ht
  rw [result,add_sub_cancel_left] at ht
  exact ite_eq_left (show Accurate m k R a s r from ht)

end

section

variable (u : AnchoredHint.Range)
local notation "m" => useRange u
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "tr" i:arg => NativeTriangle.Table (useRange u) i
local notation "low" i:arg s:arg r:arg => Associated.build (useRange u) i s false r

local notation "coin" i:arg => Associated.Coins (useRange u) i

local notation "forms" i:arg => Fin (Nat.choose (DimFamily.len (useRange u) i) 2) →
  (Fin (Nat.choose (DimFamily.len (useRange u) i) 2) ×
    Fin (Nat.choose (DimFamily.len (useRange u) i) 2)) → ZMod (modulus (atRoot i))
local notation "gap" i:arg D:arg s:arg v:arg => PhaseLink.discrepancy (useRange u) i D s v
local notation "slots" i:arg => Fin (Nat.choose (DimFamily.len (useRange u) i) 2)

local notation "err" i:arg => Reduction.loss (count i) (wideRadius i) (retries i) (2^cutoff i)

theorem conditional (hl : Hard u.dim) (c : ℕ) (P T L J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (I : Type) [Fintype I] [Nonempty I], Fintype.card I ≤ J.eval i →
        ∀ (z : (keys i) → (coin i) → I) (a : (keys i) → (coin i) → Fin c → Option (slots i))
          (D : I → ViewObserver i) (U : I → (tr i) → (tr i)) (R H : I → (tr i) → (forms i)),
          (∀ l, Mixture (StoredParity.Circuit.wires i) (D l) (P.eval i)) →
          (∀ l, Feasible m i (T.eval i) (L.eval i) (U l) (R l) (H l)) →
          (𝔼 s, 𝔼 r, charge m i (D (z s r)) (U (z s r)) (R (z s r)) (H (z s r)) (a s r) s r)
            ≤ ε i := by
  obtain ⟨ε,he,h⟩ := ExactColumns.menu u hl c P (budget T) L J
  refine ⟨fun i ↦ err i + ε i,negligible_ofReal_add PhaseContinuity.small he,?_⟩
  filter_upwards [h,smaller] with i hi hk
  intro I hI hn hj z a D U R H hd hf
  have hx := hi I hj z a D (fun l ↦ transform (U l) (R l)) H hd (fun l ↦ cost m i hk T (hf l))
  refine le_trans ?_ (add_le_add (le_refl (err i)) hx)
  have hh {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (f : A → B → ℝ) :
      err i + (𝔼 s, 𝔼 r, f s r) = 𝔼 s, 𝔼 r, (err i + f s r) := by
    simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [hh]
  exact Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun r _ ↦
    compare m i hk _ _ _ _ _ _ _

theorem menu (hl : Hard u.dim) (c : ℕ) (P T L J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (I : Type) [Fintype I] [Nonempty I], Fintype.card I ≤ J.eval i →
        ∀ (z : (keys i) → (coin i) → I) (a : (keys i) → (coin i) → Fin c → Option (slots i))
          (D : I → ViewObserver i) (U : I → (tr i) → (tr i)) (R H : I → (tr i) → (forms i)),
          (∀ l, Mixture (StoredParity.Circuit.wires i) (D l) (P.eval i)) →
          (∀ l, Feasible m i (T.eval i) (L.eval i) (U l) (R l) (H l)) →
          (∀ s r, Limited m i (R (z s r) (clean (a s r) s (low i s r))) (L.eval i) (a s r)) →
          (𝔼 s, 𝔼 r, gap i (D (z s r)) s
            (goal m i (U (z s r)) (R (z s r)) (H (z s r)) (a s r) s r)) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := conditional u hl c P T L J
  refine ⟨ε,he,?_⟩
  filter_upwards [h,ScaledProduct.room m L] with i hi hr
  intro I hI hn hj z a D U R H hd hf hs
  refine le_trans ?_ (hi I hj z a D U R H hd hf)
  refine Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun r _ ↦ ?_
  exact (uncharged m i _ _ _ _ _ _ _ _ (hs s r) hr).symm.le

end

end FormalProof4FHE.LWE.GSWOneCircular.ModularProduct
