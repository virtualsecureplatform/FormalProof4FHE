module
public import FormalProof4FHE.HasteBoots.HayateLong

@[expose] public section
/-!
# An adaptive verifier with stream responses

The verifier receives the entire stream at a bounded byte input.
Its deterministic transition can implement a variable-length
reader. Fixing all coordinates outside the core table implements
the transition with one query, even across repeated requests.
-/
namespace FormalProof4FHE.HasteBoots.HayateXofReader

open InputIndexedOracle (Input Byte Coordinate World shake block)
open HayateWire (Bounded contents)
open HayateByteDomain (D X bytes right)
open HayateProfiles (Tape)
open HayateExtra (core)
open HayateSplice (splice)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000

abbrev Stream := ℕ → Byte
structure Verifier (n : ℕ) (S : Type) where
  ask : ℕ → S → Option (Bounded n)
  advance : ℕ → S → Option Stream → S

def combine (n : ℕ) (w y : World) := splice (core (bytes n)) (w,y)

variable {n : ℕ} {S : Type} (v : Verifier n S) (w y : World) (s : S) (j : ℕ)

theorem fixed : combine n w w = w := by
  funext i
  simp [combine,splice]

theorem tapes :
    HayateByteCalls.tapes n (combine n w y) = HayateByteCalls.tapes n y :=
  HayateExtra.table_eq _ _ _

theorem outside (x : Bounded n) (i : ℕ) (h : ¬ i < 576*8) :
    shake (combine n w y) (contents x) i = shake w (contents x) i := by
  have no : ¬ ∃ a, HayateLaw.coord (bytes n) a = .inl (contents x,i) := by
    rintro ⟨⟨d,k⟩,e⟩
    have hk : k.val = i := (Prod.mk.inj (Sum.inl.inj e)).2
    exact h (hk ▸ k.isLt)
  simp [shake,combine,splice,core,no]

theorem inside (x : Bounded n) (i : ℕ) (h : i < 576*8) :
    shake (combine n w y) (contents x) i = shake y (contents x) i := by
  have eq := congrFun (congrFun (tapes (n := n) w y) ((HayateByteDomain.union n).symm x)) ⟨i,h⟩
  change shake _ (contents ((HayateByteDomain.union n) ((HayateByteDomain.union n).symm x))) i =
    shake _ (contents ((HayateByteDomain.union n) ((HayateByteDomain.union n).symm x))) i at eq
  rwa [Equiv.apply_symm_apply] at eq

def answer (w : World) (x : Bounded n) (t : Tape) (i : ℕ) :=
  if h : i < 576*8 then t ⟨i,h⟩ else shake w (contents x) i

theorem reads (x : Bounded n) :
    answer w x (block y (contents x) 0 (576*8)) = shake (combine n w y) (contents x) := by
  funext i
  rw [answer]
  split
  next h => rw [inside w y x i h]; simp [block]
  next h => rw [outside w y x i h]

def short : HayateByteCalls.Verifier n S where
  ask := v.ask
  advance i z a := v.advance i z ((v.ask i z).bind fun x => a.map (answer w x))

def run : ℕ → S
  | 0 => s
  | i+1 => let z := run i
           v.advance i z ((v.ask i z).map (fun x => shake w (contents x)))

theorem same :
    HayateByteCalls.run (short v w) y s j = run v (combine n w y) s j := by
  induction j with
  | zero => rfl
  | succ i ih =>
    rw [HayateByteCalls.run,run,ih]
    simp only [short]
    cases v.ask i (run v (combine n w y) s i) with
    | none => rfl
    | some x => simp only [Option.map_some,Option.bind_some,reads]

theorem ordinary : HayateByteCalls.run (short v w) w s j = run v w s j := by
  rw [same,fixed]

theorem same_reader : short v (combine n w y) = short v w := by
  have e : @answer n (combine n w y) = answer w := by
    funext x t i
    simp only [answer]
    split
    · rfl
    next h => rw [outside _ _ _ _ h]
  simp only [short,e]

def old := HayateByteCalls.old (short v w) w s j

theorem log :
    HayateByteCalls.old (short v w) y s j = old v (combine n w y) s j := by
  unfold old HayateByteCalls.old HayateByteCalls.final
  rw [same_reader,tapes]

theorem available (x : X n) :
    old v w s j (right n x) = some (block w (right n x) 0 64) ↔
      ∃ i < j, v.ask i (run v w s i) = some x.val := by
  rw [old,HayateByteCalls.available]
  simp only [ordinary]
  rfl

theorem no_other {x : Input} {d : Digest} (h : old v w s j x = some d) :
    ¬ HayateDomains.challenge x ∧ d = block w x 0 64 ∧
    ∃ i < j, ∃ a, v.ask i (run v w s i) = some a ∧ contents a = x := by
  have eq := HayateByteCalls.no_other _ _ _ _ h
  simp only [ordinary] at eq
  exact eq

end
end FormalProof4FHE.HasteBoots.HayateXofReader
