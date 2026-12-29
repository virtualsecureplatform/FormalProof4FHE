import FormalProof4FHE.LWE.GSWOneCircularScaledProductCorrection

/-! # Security of quadratic forms made from high product words -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ScaledProduct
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
open IntervalCover.Circuit.Gates.Accept (widen extendCost)

section

variable (m : DimFamily) (k : ℕ)
local notation "idx" => atRoot k
local notation "Ks" => Bits (m.len k)
local notation "Tr" => NativeTriangle.Table m k
local notation "Wire" => NativeTriangle.signals m k
local notation "coin" => Associated.Coins m k

local notation "low" s:arg r:arg => Associated.build m k s false r
local notation "Bodies" => TableSeed.Errors m k
local notation "phase" s:arg t:arg => TableShift.phase s t

local notation "pairs" => Nat.choose (m.len k) 2

local notation "W" => width (atRoot k)
local notation "forms" => Fin (Nat.choose (m.len k) 2) →
  Fin (Nat.choose (m.len k) 2) × Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))
local notation "B" => narrowPrecision (atRoot k)
local notation "d" => DimFamily.len m k

noncomputable def budget (T : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let t := w * (4*w+2)
  let l := w*2
  let a := l * (4*l+2)
  let e := w*(l*1+a)
  let h := l*(l*(e+(e+l*(2*a))+1)+a)
  let b := w*(w*(T+(h+h+t+w*(2*t))+1)+t)
  (size+1)*size^2*w*(T + (size^2)^2*(b+t)+t)

theorem work (hk : idx ≤ k) (T : Polynomial ℕ) : Work W d (T.eval k) ≤ (budget T).eval k := by
  have hd := m.upper k
  have hn := (Nat.choose_le_pow d 2).trans (Nat.pow_le_pow_left hd _)
  have hw : W ≤ (k+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2
  simp only [budget,Work,upperCost,extendCost,mulCost,scaleCost,adder,Polynomial.eval_add,
    Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,size_eq,
    zero_add]
  gcongr

def Feasible (T L : ℕ) (U : Tr → Tr) (R : Tr → forms) : Prop :=
  BatchSize Wire W U T ∧ (∀ c j, Has Wire W (fun Y₀ ↦ R Y₀ c j) T) ∧
    ∀ X, Short (R X) L

theorem cost (hk : idx ≤ k) (T : Polynomial ℕ) {L : ℕ} {U : Tr → Tr} {R : Tr → forms}
    (h : Feasible m k (T.eval k) L U R) :
    Builds Wire (pull (transform U R) Wire) ((budget T).eval k) :=
  (build (show modulus idx = 2 ^ W by unfold modulus; rfl) U R h.1 h.2.1).budget (work m k hk T)

theorem room (L : Polynomial ℕ) :
    ∀ᶠ i in atTop, ((m.len i).choose 2)^2 *
      (L.eval i * (m.len i + 2*narrowPrecision (atRoot i)+2)^2) ≤ 2^(atRoot i) := by
  have ht := VectorOnly.room m ((size^2)^2 * (L * (size + 2*(Polynomial.X+1)^4+2)^2))
  filter_upwards [ht,smaller] with i hi hk
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_pow,Polynomial.eval_ofNat,size_eq] at hi
  have hn := (Nat.choose_le_pow (m.len i) 2).trans (Nat.pow_le_pow_left (m.upper i) _)
  have he : narrowPrecision (atRoot i) ≤ (i+1)^4 := Nat.pow_le_pow_left (Nat.succ_le_succ hk) 4
  have hd := m.upper i
  refine le_trans ?_ ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hi)
  gcongr

def exactPhase (U : Tr → Tr) (R : Tr → forms) (s : Ks) (r : coin) : Bodies :=
  value s (U (low s r)) (R (low s r)) (rows r.2)

theorem approximate {U : Tr → Tr} {R : Tr → forms} {L : ℕ}
    (h : ∀ X, Short (R X) L) (hr : pairs^2 * (L * (d+2*B+2)^2) ≤ 2^idx) (s : Ks) (r : coin) :
    Near m k (phase s (transform U R (low s r))) (exactPhase m k U R s r) := by
  let f := Associated.fill idx pairs r.1
  have he : low s r = (rows r.2, binaryEmbed s ᵥ* rows r.2 + f) := by
    simp [Associated.build,TableSeed.table,TableSeed.entry,encode,Recycle.batch,f]
  unfold Near exactPhase
  rw [he]
  intro c
  exact (error s U R h _ f (fun _ ↦ Associated.bounded _ _) c).trans hr

end

/-! ## Selecting quadratic corrections after reading the sample -/

section

variable (u : AnchoredHint.Range)
local notation "m" => useRange u
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "tr" i:arg => NativeTriangle.Table (useRange u) i
local notation "low" i:arg s:arg r:arg => Associated.build (useRange u) i s false r

local notation "coin" i:arg => Associated.Coins (useRange u) i
local notation "baseErr" i:arg D:arg s:arg Z:arg =>
  PhaseLink.discrepancy (useRange u) i D s (TableShift.phase s Z)

local notation "forms" i:arg => Fin (Nat.choose (DimFamily.len (useRange u) i) 2) →
  (Fin (Nat.choose (DimFamily.len (useRange u) i) 2) ×
    Fin (Nat.choose (DimFamily.len (useRange u) i) 2)) → ZMod (modulus (atRoot i))
local notation "err" i:arg => Reduction.loss (count i) (wideRadius i) (retries i) (2^cutoff i)
local notation "gap" i:arg D:arg s:arg v:arg => PhaseLink.discrepancy (useRange u) i D s v
local notation "exactAt" i:arg U:arg R:arg s:arg r:arg =>
  exactPhase (useRange u) i U R s r

theorem menu (hl : Hard u.dim) (P T L J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (I : Type) [Fintype I] [Nonempty I], Fintype.card I ≤ J.eval i →
        ∀ (z : (keys i) → (coin i) → I) (D : I → ViewObserver i)
          (U : I → (tr i) → (tr i)) (R : I → (tr i) → (forms i)),
          (∀ l, Mixture (StoredParity.Circuit.wires i) (D l) (P.eval i)) →
          (∀ l, Feasible m i (T.eval i) (L.eval i) (U l) (R l)) →
          (𝔼 s, 𝔼 r, gap i (D (z s r)) s (exactAt i (U (z s r)) (R (z s r)) s r)) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := ChosenCorrection.menu u hl P (budget T) J
  refine ⟨fun i ↦ err i + ε i,negligible_ofReal_add PhaseContinuity.small he,?_⟩
  filter_upwards [h,room m L,smaller] with i hi hr hk
  intro I hI hn hj z D U R hd hf
  have hx := hi I hj z D (fun l ↦ transform (U l) (R l)) hd
    (fun l ↦ cost m i hk T (hf l))
  refine le_trans ?_ (add_le_add (le_refl (err i)) hx)
  let f := fun s r ↦ baseErr i (D (z s r)) s (transform (U (z s r)) (R (z s r)) (low i s r))
  have hw : (𝔼 s, 𝔼 r, (err i + f s r)) = err i + (𝔼 s, 𝔼 r, f s r) := by
    simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [← hw]
  refine Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun r _ ↦ ?_
  have ha := approximate m i (U := U (z s r)) (hf (z s r)).2.2 hr s r
  have hs := stable m i hk (D (z s r)) s _ _ ha
  rw [abs_sub_comm] at hs
  exact (abs_sub_le _ _ _).trans (add_le_add hs le_rfl)

end

end FormalProof4FHE.LWE.GSWOneCircular.ScaledProduct
