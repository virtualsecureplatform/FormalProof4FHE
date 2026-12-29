module
public import FormalProof4FHE.HasteBoots.HayateSetupBytes

@[expose] public section
/-!
# Reading both parent statement frames

The direct invocation omits outer vectors and announces borrow
commitments separately. Both batch formats include these vectors,
even for one PrefixAcc gate. In every case the decoder requires
the selected payload to be consumed in full.
-/
namespace FormalProof4FHE.HasteBoots.HayateParentBytes

open NativeRootMessage (Digest)
open NativeByteCodec (digest)
open NativePrefixCodec (Codec fixed product)
open InputIndexedOracle (Input)
open WhirMultiProof (Raw)
open WhirProofBytes (word)
open HayateStatementWords (Gate Mask Acc gate accumulator mask)
open HayateSetupBytes (Setup Switching Roots setup switching roots)
open HayateLocations (Version)
open HayateMessageBytes (tuple)
open HayatePayload (Stream atSlot get found ordinal prefixed)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

variable {A : Type} (v : Version) (k : ℕ)

def direct := v = .fused ∧ k = 1

instance : Decidable (direct v k) := by unfold direct; infer_instance

def name :=
  if direct v k then "HasteBoots Virtual-CMux Role-0 v16"
  else if v = .fused then "HasteBoots Fused Batched Virtual-CMux Role-0 v16"
  else "HasteBoots v17 prefix-acc fused multi-pbs v1"

def secondary :=
  if direct v k then "HasteBoots virtual-input key switch v16"
  else "HasteBoots Fused Batched Virtual-Input Role-2 v16"

def firstBorrow := "packed canonical virtual decomposition pair interior borrow roots v16"
def lastBorrow := "packed canonical virtual decomposition single interior borrow roots v16"

def gateCount := if direct v k then [] else ordinal k

def gates (small : k ≤ 1024) (c : Codec A) : Codec (Fin k → A) :=
  if direct v k then tuple c k else fixed c k (by omega)

def initialCount := if v = .fused then k else 0
def carryCount := if direct v k then 0 else k

def starts (small : k ≤ 1024) : Codec (Roots (initialCount v k)) :=
  if direct v k ∨ v = .prefixed then tuple digest (initialCount v k)
  else fixed digest (initialCount v k) (by unfold initialCount; split <;> omega)

def carries (small : k ≤ 1024) (n : ℕ) (fits : n < 2^64) : Codec (Fin (carryCount v k) → Roots n) :=
  if direct v k then tuple (roots n fits) (carryCount v k)
  else fixed (roots n fits) (carryCount v k) (by unfold carryCount; split <;> omega)

abbrev Primary := Setup × Roots 17 × (Fin k → Gate v) × (Fin k → Roots 17) ×
  Roots (initialCount v k) × (Fin (carryCount v k) → Roots 2) × (Fin k → Acc)

abbrev Secondary := Switching × Roots 6 × (Fin k → Acc) × (Fin k → Mask) × (Fin k → Raw) ×
  (Fin k → Roots 14) × (Fin (carryCount v k) → Roots 12)

variable (small : k ≤ 1024)

def rotation : Codec (Primary v k) :=
  prefixed (ordinal (if v = .fused then 16 else 17) ++ gateCount v k ++ ordinal 6)
    (product setup (prefixed [0] (product (roots 17 (by decide))
      (product (gates v k small (gate v)) (product (gates v k small (roots 17 (by decide)))
        (product (starts v k small) (product (carries v k small 2 (by decide))
          (gates v k small accumulator))))))))

def key : Codec (Secondary v k) :=
  prefixed (gateCount v k) (product switching (prefixed (ordinal 6)
    (product (roots 6 (by decide))
      (product (gates v k small accumulator) (product (gates v k small mask)
        (product (gates v k small word) (product (gates v k small (roots 14 (by decide)))
          (carries v k small 12 (by decide)))))))))

variable (xs : Stream)

def readMain := get xs (name v k) 0 (rotation v k small) id
def readKey := get xs (secondary v k) 0 (key v k small) id

theorem main_exact (x : Primary v k) : readMain v k small xs = some x ↔
    atSlot xs (name v k) 0 = some ((rotation v k small).encode x) := by
  simp only [readMain,found,id_eq,exists_eq_right]

theorem key_exact (x : Secondary v k) : readKey v k small xs = some x ↔
    atSlot xs (secondary v k) 0 = some ((key v k small).encode x) := by
  simp only [readKey,found,id_eq,exists_eq_right]

theorem main_once (x y : Primary v k)
    (hx : atSlot xs (name v k) 0 = some ((rotation v k small).encode x))
    (hy : atSlot xs (name v k) 0 = some ((rotation v k small).encode y)) : x = y :=
  (rotation v k small).encode_injective (Option.some.inj (hx.symm.trans hy))

theorem key_once (x y : Secondary v k)
    (hx : atSlot xs (secondary v k) 0 = some ((key v k small).encode x))
    (hy : atSlot xs (secondary v k) 0 = some ((key v k small).encode y)) : x = y :=
  (key v k small).encode_injective (Option.some.inj (hx.symm.trans hy))

end
end FormalProof4FHE.HasteBoots.HayateParentBytes
