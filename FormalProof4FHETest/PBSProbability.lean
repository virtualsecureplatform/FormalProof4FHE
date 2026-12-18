import FormalProof4FHE.TFHE.PBSBatch
import FormalProof4FHE.TFHE.PBSGates
import FormalProof4FHE.TFHE.PBSMass
import FormalProof4FHE.TFHE.PBSNative
import FormalProof4FHE.TFHE.PBSSearch
import FormalProof4FHE.TFHE.PBSTwiddles
import FormalProof4FHE.TFHE.PBSWordLaw

/-! Concrete per-bootstrap certificates. The numerical checks use kernel
reduction. Theorems for general traces state their hypotheses explicitly.
The ideal experiment fixes the sampling law and computes every phase. -/

open MeasureTheory
open FormalProof4FHE.TFHE.PBSCheck

namespace FormalProof4FHETest.PBSProbability

/-- Nominal proxy of a fresh level-1 ciphertext. -/
def stock : Params := { tfhepp with inputMSE := tfhepp.bkSD^2 }

/-- One extra level in each decomposition. No change to the two base widths. -/
def extraRows : Params := { stock with ksRows := 8, levels := 4 }

/-- Keep three bootstrapping levels and change the gadget base to 256. -/
def threeLevels : Params := { stock with ksRows := 8, bgBits := 8 }

/-- Preserves a radius of 1/90 on either input bit. -/
def restored : Params := { stock with ksRows := 4, ksBits := 4, levels := 7, bgBits := 4 }

/-- A 50-bit budget per step with room for two bounded inputs. -/
def sequenceParams : Params :=
  { stock with inputMSE := 1/2^49, ksRows := 2, ksBits := 8, levels := 9, bgBits := 3 }

namespace Sizing

open Tail.Search

theorem selected40 : Tail.Search.choose stock 40 (.fft 44) = some ((8,2),(4,6)) :=
  by decide +kernel

theorem nearestSelected40 :
    Tail.Search.choose stock 40 (.fft 45 .nearest) = some ((8,2),(3,8)) ∧
    keyBytes threeLevels = (7955648,61931520) := by decide +kernel

theorem restoredSelected40 :
    Tail.Search.choose stock 40 (.fft 45 .nearest) (.renew 1 90) = some ((4,4),(7,4)) ∧
    keyBytes restored = (15911296,144506880) := by decide +kernel

theorem sequenceSelected50 :
    Tail.Search.choose { stock with inputMSE := 1/2^49 } 50 (.fft 45 .nearest) (.renew 2 115) =
      some ((2,8),(9,3)) ∧
    keyBytes sequenceParams = (127290368,185794560) := by decide +kernel

theorem restoredSmallest40 (ks br : Shape)
    (h : (Goal.renew 1 90).check (configure stock ks br) 40
      (units (.fft 45 .nearest) (configure stock ks br)) = true) :
    15911296 ≤ (keyBytes (configure stock ks br)).1 ∧
      144506880 ≤ (keyBytes (configure stock ks br)).2 :=
  smallest (by decide +kernel) (by decide +kernel) restoredSelected40.1 ks br h

/-- These payloads attain the lower bounds for the tail checker even if
other decompositions may assume arbitrary nonnegative input and backend caps.
All dimensions, word sizes, noise scales and the subset switch stay fixed. -/
theorem lower40 (ks br : Shape) (v : ℚ) (u : ℕ)
    (h : Tail.check (configure { stock with inputMSE := v } ks br) 40 u = true) :
    7955648 ≤ (keyBytes (configure stock ks br)).1 ∧
      61931520 ≤ (keyBytes (configure stock ks br)).2 := by
  let p := configure { stock with inputMSE := v } ks br
  have hp : valid p = true := by
    simp only [Tail.check, Bool.and_eq_true] at h
    exact h.1.1.1
  unfold valid at hp
  obtain ⟨_,_,_,_,ht,_,_,_,_,_,_,_,_,hv⟩ := of_decide_eq_true hp
  have hk : 0 < Tail.ksTerms p := Nat.mul_pos (show 0 < 394 by decide) ht
  have hsel : Tail.Search.choose { stock with inputMSE := 0 } 40 (.phase 0) =
      some ((8,2),(3,8)) := by decide +kernel
  have ok := Tail.check_mono hk le_rfl hv (Nat.zero_le u) h
  rw [show { p with inputMSE := 0 } = configure { stock with inputMSE := 0 } ks br from rfl] at ok
  rw [← sign_eq] at ok
  have hs := smallest (by decide +kernel) (by decide +kernel) hsel ks br ok
  exact hs

/-- Simultaneously smallest stored keys among all passing decompositions
using the stock dimensions, noise scales, fresh input and FFT contract. -/
theorem smallest40 (ks br : Shape)
    (h : Tail.check (configure stock ks br) 40 (units (.fft 44) (configure stock ks br)) = true) :
    7955648 ≤ (keyBytes (configure stock ks br)).1 ∧
      82575360 ≤ (keyBytes (configure stock ks br)).2 := by
  rw [← sign_eq] at h
  exact smallest (by decide +kernel) (by decide +kernel) selected40 ks br h

/-- No decomposition passes the same test at this weaker precision. -/
theorem noMatch40 (ks br : Shape) :
    Tail.check (configure stock ks br) 40 (units (.fft 40) (configure stock ks br)) = false := by
  have h : Tail.Search.choose stock 40 (.fft 40) = none := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro ok
  rw [← sign_eq] at ok
  have ha := complete (bits := 40) (goal := .sign) (b := .fft 40) (p := stock) (ks := ks) (br := br)
    (by decide +kernel) (by decide +kernel) ok
  simp [h] at ha

end Sizing

theorem range40 (v : ℚ) (u : ℕ) :
    Tail.check { extraRows with inputMSE := v } 40 u = true ↔
      0 ≤ v ∧ v ≤ Tail.inputLimit extraRows 40 ∧ u ≤ 608272 :=
  Tail.limits_iff (by decide +kernel) v u

theorem input40 : 1/2^21 ≤ Tail.inputLimit extraRows 40 ∧
    Tail.inputLimit extraRows 40 < 1/2^20 := by decide +kernel

/-- Exact tradeoff between key-generation error in a row body and the
error in each CMUX output coefficient. Units are multiples of 2^(-32). -/
theorem componentRange40 (k c : ℕ) :
    Tail.check extraRows 40 (Tail.componentBudget extraRows k c) = true ↔
      (k = 0 ∧ c ≤ 593) ∨ (k = 1 ∧ c ≤ 337) ∨ (k = 2 ∧ c ≤ 81) := by
  have hv : 0 ≤ extraRows.inputMSE ∧ extraRows.inputMSE ≤ Tail.inputLimit extraRows 40 :=
    by decide +kernel
  rw [range40 extraRows.inputMSE, and_iff_right hv.1, and_iff_right hv.2]
  change 262144*k + 1025*c ≤ 608272 ↔ _
  omega

/-- Exhaustive statement for the two stock base widths. At the chosen
input and backend caps, 8 and 4 are the smallest passing row counts. -/
theorem fixedBaseCounts (t l : ℕ) :
    Tail.check { stock with ksRows := t, levels := l } 40 1025 = true ↔
      t = 8 ∧ (l = 4 ∨ l = 5) := by
  constructor
  · intro h
    simp only [Tail.check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp, _⟩, ha⟩, ho⟩ := h
    unfold valid at hp
    obtain ⟨_,_,_,_,_,_,_,hk,_,_,hg,_⟩ := of_decide_eq_true hp
    change t * 2 ≤ 16 at hk
    change l * 6 < 32 at hg
    have ht : 8 ≤ t := by
      by_contra! ht
      have fail : ∀ i : Fin 8,
          let p := { stock with ksRows := i.val }
          Tail.fits 40 (Tail.addressRadius p) (Tail.addressProxy p) = false := by decide +kernel
      exact Bool.noConfusion ((fail ⟨t, ht⟩).symm.trans ha)
    have hl : 4 ≤ l := by
      by_contra! hl
      have fail : ∀ i : Fin 4,
          let p := { stock with levels := i.val }
          Tail.fits 40 (Tail.outputRadius p 1025) (Tail.outputProxy p) = false := by decide +kernel
      exact Bool.noConfusion ((fail ⟨l, hl⟩).symm.trans ho)
    omega
  · rintro ⟨rfl, rfl | rfl⟩ <;> decide +kernel

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem extraRows40 (m : Tail.NoiseModel extraRows 1025 μ) (message : Ω → Bool)
    (t : Tail.PhaseTrace m message) :
    μ.real {ω | Tail.decodeWord (t.word ω) ≠ message ω} ≤ 1 / 2^40 :=
  Tail.soundWords (bits := 40) (by decide +kernel) t

/-- The input may already be noisy, provided it meets the conditional
proxy model. The backend cap can be chosen independently. -/
theorem withinRange40 {v : ℚ} {u : ℕ} (hv : 0 ≤ v) (h : v ≤ Tail.inputLimit extraRows 40)
    (hu : u ≤ 608272)
    (m : Tail.NoiseModel { extraRows with inputMSE := v } u μ) (message : Ω → Bool)
    (e : Tail.Execution m message) :
    μ.real {ω | Tail.decodeWord (e.word ω) ≠ message ω} ≤ 1 / 2^40 :=
  Tail.soundExecution ((range40 v u).mpr ⟨hv, h, hu⟩) e

theorem stock40 (m : Tail.NoiseModel stock 1025 μ) (l : Tail.MeanModel m ⟨1,256⟩)
    (message : Ω → Bool) (t : Tail.PhaseTrace m message) :
    μ.real {ω | Tail.decodeWord (t.word ω) ≠ message ω} ≤ 1 / 2^40 :=
  Tail.soundMeanWords (bits := 40) (by decide +kernel) l t

/-- Conditional fresh Gaussian draws suffice for the extra-row variant. -/
theorem freshExtraRows40 (m : Tail.FreshModel extraRows 1025 μ) (message : Ω → Bool)
    (t : Tail.PhaseTrace (m.toNoiseModel rfl) message) :
    μ.real {ω | Tail.decodeWord (t.word ω) ≠ message ω} ≤ 1 / 2^40 :=
  extraRows40 (m.toNoiseModel rfl) message t

/-- Local switch and CMUX equations suffice, with no global assumption
about the accumulated error or the address selected at extraction. -/
theorem freshSteps40 (m : Tail.FreshModel extraRows 1025 μ) (message : Ω → Bool)
    (e : Tail.Execution (m.toNoiseModel rfl) message) :
    μ.real {ω | Tail.decodeWord (e.word ω) ≠ message ω} ≤ 1 / 2^40 :=
  Tail.soundExecution (bits := 40) (by decide +kernel) e

/-- Primitive Gaussian candidates independent of the current selection
and sum discharge the conditional-law requirement of freshSteps40. -/
theorem tableSteps40 (m : Tail.TableModel extraRows 1025 μ) (message : Ω → Bool)
    (e : Tail.Execution (m.toFresh.toNoiseModel rfl) message) :
    μ.real {ω | Tail.decodeWord (e.word ω) ≠ message ω} ≤ 1 / 2^40 :=
  freshSteps40 m.toFresh message e

/-- Starting at the fresh input, sampled table words and coefficientwise
updates suffice to bound the probability of a wrong decoded output. -/
theorem run40 (message : Ω → Bool) (t : Tail.Words.Run extraRows 1025 μ message) :
    μ.real {ω | Tail.decodeWord (t.rotation ω).word ≠ message ω} ≤ 1 / 2^40 :=
  Tail.Words.soundRun (bits := 40) (by decide +kernel) t

/-- The stock decomposition also requires the two conditional mean caps. -/
theorem stockRun40 (message : Ω → Bool) (t : Tail.Words.Run stock 1025 μ message)
    (l : Tail.MeanModel t.noise ⟨1,256⟩) :
    μ.real {ω | Tail.decodeWord (t.rotation ω).word ≠ message ω} ≤ 1 / 2^40 :=
  Tail.Words.soundMeanRun (bits := 40) (by decide +kernel) t l

open Tail.Words

def gateParams (g : Gate) : Params := { extraRows with inputMSE := g.proxy extraRows }

theorem gateInput (g : Gate) :
    (gateParams g).inputMSE = 1/2^49 ∨ (gateParams g).inputMSE = 1/2^47 := by
  cases g <;> decide +kernel

/-- All ten level-1 two-input HomGate operations. The input and table
laws include two independent fresh ciphertext errors and the key errors. -/
theorem gate40 (g : Gate) (s : Setup (gateParams g)) (a b : Bool)
    (lib : Fourier.Library (gateParams g)) (h : Fourier.Accurate lib (1/2^44)) :
    (lawWith (gateParams g) (g.distribution (gateParams g))).real
      {x | lib.execute s (g.center a b) (words x) positive ≠ g.truth a b} ≤ 1 / 2^40 := by
  have ok : Tail.check (gateParams g) 40 394369 = true := by cases g <;> decide +kernel
  exact g.fftBound ok rfl s lib h
    (Fourier.caps_of_check (p := gateParams g) (k := 1) (c := 129) (precision := 44)
      (show Tail.transformCaps extraRows 44 1 129 = true by decide +kernel))
    (show Tail.componentBudget extraRows 1 129 ≤ 394369 by decide +kernel) a b

/-- The ideal input law can be replaced by any independent incoming
phase-error law with the certified proxy, including a non-Gaussian law. -/
theorem input40WithBackend (v : InputLaw extraRows) (s : Setup extraRows)
    (f : Backend extraRows) (hu : Bounded s f 608272) (bit : Bool) :
    (lawWith extraRows v.measure).real {x | s.result f bit (words x) ≠ bit} ≤ 1 / 2^40 :=
  soundInput (bits := 40) (by decide +kernel) v s f hu bit

/-- Fixed arbitrary masks and keys, independent ideal normal draws, and
exact arithmetic. The word equations and table independence
are now proved, including for adaptively chosen rotation digits. -/
theorem exact40 (s : Setup extraRows) (bit : Bool) :
    (idealLaw extraRows).real {x | s.result 0 bit (words x) ≠ bit} ≤ 1 / 2^40 :=
  soundExact (bits := 40) (u := 0) (by decide +kernel) rfl s bit

/-- A numerical backend may depend on the current block. Any phase
allowance through the certified endpoint suffices for this experiment. -/
theorem ideal40 (s : Setup extraRows) (bit : Bool) (f : Backend extraRows)
    (hu : Bounded s f 608272) :
    (idealLaw extraRows).real {x | s.result f bit (words x) ≠ bit} ≤ 1 / 2^40 :=
  soundIdeal (bits := 40) (by decide +kernel) rfl s f hu bit

theorem numeric40 (s : Setup extraRows) (bit : Bool) (n : Numerical extraRows 2 81) :
    (idealLaw extraRows).real {x | n.execute s (encodeWord bit) (words x) positive ≠ bit} ≤
      1 / 2^40 :=
  n.refresh (bits := 40) (u := 607313) (by decide +kernel) rfl s (by decide +kernel) bit

/-- A sufficient library precision. This leaves the numerical accuracy
of the chosen FFT implementation as an explicit hypothesis. -/
theorem fft40 (s : Setup extraRows) (lib : Fourier.Library extraRows)
    (h : Fourier.Accurate lib (1/2^44)) (bit : Bool) :
    (idealLaw extraRows).real {x | lib.execute s (encodeWord bit) (words x) positive ≠ bit} ≤
      1 / 2^40 :=
  lib.refresh (bits := 40) (u := 394369) s (by decide +kernel) rfl h
    (Fourier.caps_of_check (k := 1) (c := 129) (by decide +kernel)) (by decide +kernel) bit

/-- Local floating-point obligations suffice for this configuration. -/
theorem local40 (s : Setup extraRows) (lib : Fourier.Library extraRows)
    (h : Fourier.Stockham.Local lib) (bit : Bool) :
    (idealLaw extraRows).real {x | lib.execute s (encodeWord bit) (words x) positive ≠ bit} ≤
      1 / 2^40 :=
  fft40 s lib (h.accurate (by decide +kernel)) bit

/-- A three-level programmable bootstrap with round-to-nearest integer
conversion. The theorem holds at every certified lookup-table center. -/
theorem nearest40 (s : Setup threeLevels) (lib : Fourier.Library threeLevels)
    (h : Fourier.Stockham.Local lib .nearest)
    (lut : LUT) (center : ℤ) (bit : Bool) (hw : checkWindow lut center bit = true) :
    (idealLaw threeLevels).real {x | lib.execute s center (words x) lut ≠ bit} ≤ 1 / 2^40 :=
  lib.lookup (bits := 40) (u := 196800) s (by decide +kernel) rfl
    (h.accurate (d := 45) (by decide +kernel))
    (Fourier.caps_of_check (k := 0) (c := 192) (by decide +kernel))
    (by decide +kernel) ((checkWindow_iff _ _ _).mp hw)

def threeGate (g : Gate) : Params := { threeLevels with inputMSE := g.proxy threeLevels }

theorem nearestGate40 (g : Gate) (s : Setup (threeGate g)) (a b : Bool)
    (lib : Fourier.Library (threeGate g)) (h : Fourier.Stockham.Local lib .nearest) :
    (lawWith (threeGate g) (g.distribution (threeGate g))).real
      {x | lib.execute s (g.center a b) (words x) positive ≠ g.truth a b} ≤ 1 / 2^40 := by
  have ok : Tail.check (threeGate g) 40 196800 = true := by cases g <;> decide +kernel
  exact g.fftBound ok rfl s lib (h.accurate (d := 45)
    (show Tail.supportsStockham threeLevels 45 = true by decide +kernel))
    (Fourier.caps_of_check (p := threeGate g) (k := 0) (c := 192)
      (show Tail.transformCaps threeLevels 45 0 192 .nearest = true by decide +kernel))
    (show Tail.componentBudget threeLevels 0 192 ≤ 196800 by decide +kernel) a b

open Tail.Words.Fourier.Stockham

/-- Up to 1024 refreshes and gates with absolute weights summing to
at most two. Each evaluation uses an independent draw of the key errors.
The input registers must already satisfy the phase tolerance. -/
theorem program40 {n m : ℕ} (hn : n ≤ 1024)
    (points : List Roots.Point) (ok : Roots.checkTable points = true)
    (s : Setup sequenceParams) (rows : RowLaws sequenceParams)
    (code : Fin n → Native.Instruction sequenceParams m)
    (hs : ∀ i, (code i).setup.highKey = s.highKey) (hw : ∀ i, (code i).op.weight ≤ 2)
    (init : Native.Registers m) (hr : Native.ValidRegisters s 115 init) :
    (Measure.pi (fun _ : Fin n => Native.keyWords rows)).real
      {x | ∃ j ≤ n, ¬ Native.ValidRegisters s 115
        (runSteps init (fun i => (code i).run ((Roots.verified points ok).library sequenceParams)
          (by decide +kernel)) x j)} ≤ 1 / 2^40 := by
  have hp : valid sequenceParams = true := by decide +kernel
  have h : (Tail.Search.Goal.renew 2 115).check sequenceParams 50 18450 = true := by decide +kernel
  have hc : Tail.transformCaps sequenceParams 45 0 18 .nearest = true := by decide +kernel
  have ha := (Roots.verified points ok).accurate hp
    (show Tail.supportsStockham sequenceParams 45 = true by decide +kernel) .nearest
  exact (Native.program _ s hp h rfl (by decide +kernel) rows ha (Fourier.caps_of_check hc)
    (by decide +kernel) code hs hw init hr).trans (batch_budget (target := 40) (extra := 10) hn)

/-- Each fixed input within 1/90 of the programmed center returns a
ciphertext within 1/90 of the requested encoding with probability at
least 1 - 2^(-40), under the independent key error laws. -/
theorem restored40 (points : List Roots.Point) (ok : Roots.checkTable points = true)
    (s : Setup restored) (rows : RowLaws restored) (lut : LUT) (center : ℤ) (bit : Bool)
    (hw : checkWindow lut center bit = true) (ct : Native.Cipher)
    (hi : Within (Native.phase s ct) center (1/90)) :
    (Native.keyLaw rows).real {x | ¬ Within
      (Native.phase s (Native.process ((Roots.verified points ok).library restored)
        s (by decide +kernel) ct (words x) lut)) (encodeWord bit) (1/90)} ≤ 1 / 2^40 := by
  have hp : valid restored = true := by decide +kernel
  have h : (Tail.Search.Goal.renew 1 90).check restored 40 28700 = true := by decide +kernel
  have hc : Tail.transformCaps restored 45 0 28 .nearest = true := by decide +kernel
  have ha := (Roots.verified points ok).accurate hp
    (show Tail.supportsStockham restored 45 = true by decide +kernel) .nearest
  have hit : Within (Native.phase s ct) center (((1:ℕ):ℝ) / ((90:ℕ):ℝ)) := by
    push_cast
    exact hi
  simpa only [Nat.cast_ofNat] using Native.restores _ s hp h rfl (by decide +kernel)
    rows ha (Fourier.caps_of_check hc) (by decide +kernel) ((checkWindow_iff _ _ _).mp hw) ct hit

/-- The finite-exponent interleaved program, with only integer checks
on the supplied trigonometric coefficients and programmed lookup window. -/
theorem table40 (points : List Roots.Point) (ok : Roots.checkTable points = true)
    (s : Setup threeLevels) (lut : LUT) (center : ℤ) (bit : Bool)
    (hw : checkWindow lut center bit = true) :
    (idealLaw threeLevels).real
      {x | ((Roots.verified points ok).library threeLevels).execute s center (words x) lut ≠ bit}
      ≤ 1 / 2^40 :=
  nearest40 s _ ((Roots.verified points ok).library_local (by decide +kernel)
    (d := 45) (by decide +kernel) .nearest) lut center bit hw

theorem tableGate40 (points : List Roots.Point) (ok : Roots.checkTable points = true)
    (g : Gate) (s : Setup (threeGate g)) (a b : Bool) :
    (lawWith (threeGate g) (g.distribution (threeGate g))).real
      {x | ((Roots.verified points ok).library (threeGate g)).execute
        s (g.center a b) (words x) positive ≠ g.truth a b} ≤ 1 / 2^40 :=
  nearestGate40 g s a b _ ((Roots.verified points ok).library_local (p := threeGate g)
    (by cases g <;> decide +kernel)
    (show Tail.supportsStockham threeLevels 45 = true by decide +kernel) .nearest)

/-- The only distributional requirements are independence of the
coordinates and the two certified proxies after quantization. -/
theorem sampled40 (points : List Roots.Point) (ok : Roots.checkTable points = true)
    (rows : RowLaws threeLevels) (s : Setup threeLevels) (lut : LUT) (center : ℤ) (bit : Bool)
    (hw : checkWindow lut center bit = true) :
    (samplingLaw threeLevels rows.br.measure rows).real
      {x | Native.execute ((Roots.verified points ok).library threeLevels)
        s center (words x) lut ≠ bit} ≤ 1 / 2^40 :=
  Native.lookup (bits := 40) (u := 196800) _ s (by decide +kernel) rfl (by decide +kernel)
    (.sampled threeLevels rows.br rfl)
    ((Roots.verified points ok).accurate (p := threeLevels) (by decide +kernel)
      (d := 45) (by decide +kernel) .nearest)
    (Fourier.caps_of_check (k := 0) (c := 192) (by decide +kernel))
    (by decide +kernel) ((checkWindow_iff _ _ _).mp hw) rows

omit [StandardBorelSpace Ω] in
/-- The same bound on any probability space supplying independent error
words, with secrets and masks chosen from an independent source. -/
theorem source40 {A : Type*} [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (points : List Roots.Point) (ok : Roots.checkTable points = true)
    (rows : RowLaws threeLevels) (d : WordSource μ rows.br.measure rows)
    (seed : Ω → A) (hs : AEMeasurable seed μ) (hi : ProbabilityTheory.IndepFun seed d.draw μ)
    (setup : A → Setup threeLevels) (lut : LUT) (center : ℤ) (bit : Bool)
    (hw : checkWindow lut center bit = true) :
    μ.real {ω | Native.execute ((Roots.verified points ok).library threeLevels)
      (setup (seed ω)) center (values (d.draw ω)) lut ≠ bit} ≤ 1 / 2^40 :=
  d.randomSetup seed hs hi setup
    (fun s x => Native.execute ((Roots.verified points ok).library threeLevels)
      s center x lut ≠ bit)
    (fun s => sampled40 points ok rows s lut center bit hw)

/-- The exact weights of two finite symmetric word distributions suffice. -/
theorem discrete40 (points : List Roots.Point) (ok : Roots.checkTable points = true)
    (low high : List ℕ) (j k : ℕ)
    (hl : Tail.Mass.check low 16 threeLevels.keySD j = true)
    (hh : Tail.Mass.check high 32 threeLevels.bkSD k = true)
    (s : Setup threeLevels) (lut : LUT) (center : ℤ) (bit : Bool)
    (hw : checkWindow lut center bit = true) :
    (samplingLaw threeLevels (Tail.Mass.law 32 high)
      ⟨Tail.Mass.checked low hl,Tail.Mass.checked high hh⟩).real
      {x | Native.execute ((Roots.verified points ok).library threeLevels)
        s center (words x) lut ≠ bit} ≤ 1 / 2^40 :=
  sampled40 points ok ⟨Tail.Mass.checked low hl,Tail.Mass.checked high hh⟩ s lut center bit hw

/-- One bootstrap including the word-level switch, CMUX and decryption. -/
theorem word40 (points : List Roots.Point) (ok : Roots.checkTable points = true)
    (s : Setup threeLevels) (lut : LUT) (center : ℤ) (bit : Bool)
    (hw : checkWindow lut center bit = true) :
    (idealLaw threeLevels).real
      {x | Native.execute ((Roots.verified points ok).library threeLevels)
        s center (words x) lut ≠ bit} ≤ 1 / 2^40 :=
  sampled40 points ok (.normal threeLevels) s lut center bit hw

theorem wordGate40 (points : List Roots.Point) (ok : Roots.checkTable points = true)
    (g : Gate) (s : Setup (threeGate g)) (a b : Bool) :
    (lawWith (threeGate g) (g.distribution (threeGate g))).real
      {x | Native.execute ((Roots.verified points ok).library (threeGate g))
        s (g.center a b) (words x) positive ≠ g.truth a b} ≤ 1 / 2^40 := by
  have hp : valid (threeGate g) = true := by cases g <;> decide +kernel
  simp only [Native.execute_eq _ s hp rfl (show 0 < Tail.switched threeLevels by decide +kernel)]
  exact tableGate40 points ok g s a b

/-- The four usable centers of an arbitrary two-half negacyclic table.
The bound is per evaluation at any one of the four centers. -/
theorem wordHalves40 (points : List Roots.Point) (ok : Roots.checkTable points = true)
    (s : Setup threeLevels) (a b : Bool) (i : Fin 4) :
    (idealLaw threeLevels).real
      {x | Native.execute ((Roots.verified points ok).library threeLevels)
        s ((2*(i.val:ℤ)+1)*2^29) (words x) (halves a b) ≠
        (if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then !a else !b)}
      ≤ 1 / 2^40 := by
  apply word40
  apply (checkWindow_iff _ _ _).mpr
  obtain ⟨h₀,h₁,h₂,h₃⟩ := halves_windows a b
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

/-- Any table accepted at the specified center is supported. -/
theorem lookup40 (s : Setup extraRows) (f : Backend extraRows) (hu : Bounded s f 1025)
    (lut : LUT) (center : ℤ) (bit : Bool) (hw : checkWindow lut center bit = true) :
    (idealLaw extraRows).real {x | s.evaluate f center (words x) lut ≠ bit} ≤ 1 / 2^40 :=
  idealLookup (bits := 40) (by decide +kernel) rfl s f hu ((checkWindow_iff _ _ _).mp hw)

/-- The second half of this nonconstant table returns false at +3/8. -/
example (s : Setup extraRows) :
    (idealLaw extraRows).real {x | s.evaluate 0 (3*2^29) (words x) (halves true false) ≠ false}
      ≤ 1 / 2^40 :=
  lookup40 s 0 (exactBounded s 1025) _ _ _ (by decide +kernel)

/-- With all other constants fixed, changing just one decomposition cannot
pass the worst-case rounding test. The example changes one field in each. -/
theorem bothChangesNecessary (t k l g : ℕ)
    (h : (t = 7 ∧ k = 2) ∨ (l = 3 ∧ g = 6)) :
    Tail.check { stock with ksRows := t, ksBits := k, levels := l, bgBits := g }
      40 1025 = false := by
  have ha : Tail.fits 40 (Tail.addressRadius stock) (Tail.addressProxy stock) = false :=
    by decide +kernel
  have ho : Tail.fits 40 (Tail.outputRadius stock 1025) (Tail.outputProxy stock) = false :=
    by decide +kernel
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let c := { stock with ksRows := 7, ksBits := 2, levels := l, bgBits := g }
    have h' : Tail.fits 40 (Tail.addressRadius c) (Tail.addressProxy c) = false := ha
    change Tail.check c 40 1025 = false
    rw [Tail.check, h', Bool.and_false, Bool.false_and]
  · let c := { stock with ksRows := t, ksBits := k, levels := 3, bgBits := 6 }
    have h' : Tail.fits 40 (Tail.outputRadius c 1025) (Tail.outputProxy c) = false := ho
    change Tail.check c 40 1025 = false
    rw [Tail.check, h', Bool.and_false]

end FormalProof4FHETest.PBSProbability
