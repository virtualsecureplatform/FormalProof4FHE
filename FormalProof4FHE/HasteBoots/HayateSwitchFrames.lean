module
public import FormalProof4FHE.HasteBoots.HayateSwitchChain
public import FormalProof4FHE.HasteBoots.HayateSwitchGoldWire
public import FormalProof4FHE.HasteBoots.HayateSwitchReads

@[expose] public section
/-! Field messages from the projected transcript. Sample coordinates come
first in the reply vector and the row index varies fastest. All extension
limbs are in the order used by the terminal check. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open HayateGoldSix NativeFields

variable {S : Type} {d t : ℕ} {p : Plan K}
def fieldFrame (label : Byte) (v : List K) : Frame := ⟨label,Wire.fields (v.map sextic)⟩

theorem fieldFrame_inj (label : Byte) : Function.Injective (fieldFrame label) := by
  intro xs ys h
  have e := fields_inj (congrArg Frame.data h)
  exact (vector_sextic _).symm.trans ((congrArg (List.map value) e).trans (vector_sextic _))

def flatten (r : Table (Fin t) d K) : List K :=
  List.ofFn fun i : Fin (t * 2^d) =>
    let j := finProdFinEquiv.symm i
    r j.1 (bitIndex d j.2)

theorem flatten_at (r : Table (Fin t) d K) (j : Fin t) (i : Fin (2^d)) :
    (flatten r)[j.val * 2^d + i.val]'(by
      simpa [flatten,finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using
        (finProdFinEquiv (j,i)).isLt) = r j (bits i) := by
  have eq : j.val * 2^d + i.val = (finProdFinEquiv (j,i)).val := by
    simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  simp only [flatten,eq,List.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]
  rfl

theorem flatten_inj : Function.Injective (flatten (t := t) (d := d)) := by
  intro a b eq
  have h := List.ofFn_injective eq
  funext j r
  obtain ⟨i,rfl⟩ := (bitIndex d).surjective r
  simpa using congrFun h (finProdFinEquiv (j,i))


def targetsOrder (v : Bits d → K) := List.ofFn fun i => v (bitIndex d i)

theorem targetsOrder_inj : Function.Injective (targetsOrder (d := d)) := by
  intro a b eq
  funext r
  obtain ⟨i,rfl⟩ := (bitIndex d).surjective r
  exact congrFun (List.ofFn_injective eq) i

def Encoding.field {X : Type} (label : Byte)
    (tag : label = 6 ∨ label = 10 ∨ label = 12)
    (pack : X → List K) (inj : Function.Injective pack) : Encoding S X where
  put _ x := [fieldFrame label (pack x)]
  ok _ _ := True
  len _ _ _ _ := rfl
  quiet _ x := by
    rcases tag with rfl|rfl|rfl <;> rfl
  inject _ _ _ _ _ _ eq := inj (fieldFrame_inj _ (List.singleton_inj.mp eq))

def answers (p : Plan K) : Encoding S p.Replies :=
  Encoding.field 6 (by decide) flatten flatten_inj

def table (p : Plan K) : Encoding S p.Message :=
  Encoding.field 12 (by decide) List.ofFn List.ofFn_injective

def quadratic : Encoding S (Poly2 K) :=
  Encoding.field 10 (by decide) (fun p => [p.1,p.2]) (by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simpa using h)

structure Metadata where
  mode : Mode
  roots : ℕ → Digest

def word (b : Registry) (p : Plan K) (root : Digest) : p.Columns :=
  Backend.oracle (extColumn basis) b.cache root p.n.log2

def base (b : Registry) (p : Plan K) (root : Digest) : Table p.Col p.d Goldilocks :=
  fun i r => WhirMultiProof.baseValue
    (Backend.frozen (2^p.d) b.cache root p.n.log2 i.val ((bitIndex p.d).symm r))

def child (b : Registry) (p : Plan K) (i : ℕ) : Encoding Metadata p.Columns where
  put m _ := [⟨8,List.ofFn (m.roots i)⟩]
  ok m y := y = word b p (m.roots i)
  len _ _ _ _ := rfl
  quiet _ _ := rfl
  inject m _ n _ h k eq := by
    have same : m.roots i = n.roots i :=
      List.ofFn_injective (congrArg Frame.data (List.singleton_inj.mp eq))
    rw [h,k,same]
end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
