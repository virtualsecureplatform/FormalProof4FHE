module
public import FormalProof4FHE.HasteBoots.HayateSetupBytes

@[expose] public section
/-!
# Native PQ128 profile and basis table

The profile encodes the 216 coordinates as bincode u128 integers.
The four matrix contexts encode the same coordinates as Goldilocks
coefficients. The extension descriptor uses fixed u128 words.
-/
namespace FormalProof4FHE.HasteBoots.HayateProfileBytes

open InputIndexedOracle (Input)
open NativeTranscript (utf8)
open NativeExtensionDescriptor (entry tableBytes canonical_entry)
open NativeFields (goldilocksModulus)
open TranscriptFrame (littleEndian)
open HayateGoldSix (basis sextic basis_power)
open HayatePayload (ordinal)
open HayateSetupBytes (suite params)
open HayateParameterLog (modulus)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateRounds (schedule)
open HayateDrawPlan (queries)
open Polynomial NativeExtensionFields
set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

abbrev Coordinates := Fin 6 → Fin 6 → Fin 6 → ℕ

def entries (a : Coordinates) := (List.finRange 6).flatMap fun i =>
  (List.finRange 6).flatMap fun j => (List.finRange 6).map fun k => a i j k

def products := entries (entry 6 7)

theorem product (i j k : Fin 6) :
    (basis.equivFun (basis i * basis j) k).val = entry 6 7 i j k := by
  refine canonical_entry (by decide : 1 < goldilocksModulus) 7 (by decide) basis
    (AdjoinRoot.root sextic) basis_power ?_ i j k
  exact root_X_pow_sub_C_pow 6 (7 : NativeFields.Goldilocks)

theorem basis_order : products =
    entries (fun i j k => (basis.equivFun (basis i * basis j) k).val) := by
  simp only [product,products]

theorem count : products.length = 216 := by decide +kernel

theorem small (n : ℕ) (h : n ∈ products) : n = 0 ∨ n = 1 ∨ n = 7 := by
  simp only [products,entries,List.mem_flatMap,List.mem_map] at h
  obtain ⟨i,_,j,_,k,_,rfl⟩ := h
  unfold entry
  split_ifs <;> simp

theorem descriptor :
    NativeExtensionDescriptor.basisDescriptor basis =
    littleEndian 8 6 ++ products.flatMap (littleEndian 16) := by
  rw [HayateGoldSix.descriptor_eq]
  simp only [NativeExtensionDescriptor.descriptor,tableBytes,products,entries,
    List.flatMap_assoc,List.flatMap_map]

def words (write : ℕ → Input) := ordinal 216 ++ products.flatMap write

theorem word_bytes (n : ℕ) (h : n ∈ products) :
    ordinal n = [⟨n % 256,Nat.mod_lt _ (by decide)⟩] := by
  rcases small n h with rfl|rfl|rfl <;> rfl

def text (s : Input) := ordinal s.length ++ s

def transcript := utf8 "framed-shake256-atomic-columns-v5-batchfold-unit-columns-1"

def app := utf8 "HasteBoots typed classical prime v1"

def profileLabel := "classical trusted profile"

def tag := utf8 "HasteBoots classical profile v1"

variable (p : Protocol16BlowupProfile)

def beta := (schedule p true true).logBlowup

def blowup := 2 ^ beta p

def t := (queries p).first

def role (d : ℕ) := params [d,8,t p,0,0]

def specification :=
  ordinal 5 ++ [18,21,8,11].flatMap (role p) ++ ordinal (blowup p) ++ [0]

def profile := ordinal 5 ++ specification p ++ text modulus ++ ordinal 6 ++
  words ordinal ++ text suite ++ text transcript ++ [0,0]

def input := tag ++ profile p

theorem initial :
    (schedule p true true).queries.head? = some (t p) ∧
    (schedule p true false).queries.head? = some (t p) ∧
    (schedule p true false).logBlowup = beta p := by
  cases p <;> decide +kernel

theorem tagged : ¬ HayateDomains.challenge (input p) :=
  HayateHashInputs.profile _

theorem distinct : app ≠ HayateChildren.app := by decide +kernel

theorem fits : app.length < TranscriptFrame.lengthLimit := by decide +kernel

end FormalProof4FHE.HasteBoots.HayateProfileBytes
