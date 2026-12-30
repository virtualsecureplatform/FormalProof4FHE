module
public import FormalProof4FHE.HasteBoots.HayateSwitchKeySize

@[expose] public section
/-! The projected setup preimage in Rust order. Each row contributes
exactly width minus one canonical words. The leading one is implicit.
The six schedule entries have fixed roots, row counts and query counts. -/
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

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Parameters
open NativeFields (Goldilocks)
open TranscriptFrame (littleEndian_length)


def count (i : Fin 6) := (stage i).N * ((stage i).w - 1)

def layout (i : Fin 6) : Weights Goldilocks i ≃ (Fin (count i) → Goldilocks) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

theorem row_major (i : Fin 6) (xs : Weights Goldilocks i)
    (j : Fin (stage i).N) (l : Fin ((stage i).w-1)) :
    layout i xs (finProdFinEquiv (j,l)) = xs j l ∧
    (finProdFinEquiv (j,l)).val = j.val*((stage i).w-1) + l.val := by
  constructor
  · change Function.uncurry xs (finProdFinEquiv.symm (finProdFinEquiv (j,l))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

def limb (x : Goldilocks) := raw (gold x)
theorem limb_len (x : Goldilocks) : (limb x).length = 8 := raw_len _
theorem limb_inj : Function.Injective limb := by
  intro x y eq
  rw [← gold_eq x,← gold_eq y,raw_inj eq]

def header (i : Fin 6) :=
  let s := stage i
  littleEndian 8 (2^(depth i)) ++ littleEndian 8 s.rate ++ littleEndian 8 s.w ++
    littleEndian 8 s.samples ++ littleEndian 8 s.draws ++ limb (liveRoots i)

def body (a : Setup) (i : Fin 6) := header i ++ array limb (layout i (a i))

def record (a : Setup) (i : Fin 6) := littleEndian 8 (stage i).K ++ body a i

def tail (a : Setup) : SetupTail
  | false => body a 0 ++ record a 1
  | true => body a 2 ++ record a 3 ++ record a 4 ++ record a 5

def bytes (a : Setup) : Bool → Bytes
  | false => utf8 "hayate/prs/setup/v1" ++ record a 0 ++ record a 1
  | true => utf8 "hayate/prs/setup/v1" ++ record a 2 ++ record a 3 ++ record a 4 ++ record a 5

theorem preimage (a : Setup) (r : Bool) : setupInput r (tail a r) = bytes a r := by
  cases r <;> simp only [setupInput,tail,bytes,record,List.append_assoc] <;> rfl

theorem body_len (a : Setup) (i : Fin 6) : (body a i).length = 48 + count i * 8 := by
  simp only [body,header,List.length_append,littleEndian_length,limb_len,array_len _ limb_len]

theorem record_len (a : Setup) (i : Fin 6) : (record a i).length = 56 + count i * 8 := by
  rw [record,List.length_append,littleEndian_length,body_len,← Nat.add_assoc]

theorem size (a : Setup) (r : Bool) :
    (bytes a r).length = if r then 67371251 else 589955 := by
  cases r <;> simp only [bytes,List.length_append,record_len] <;> decide +kernel

theorem proper (a : Setup) : Size.Proper (tail a) := by
  intro r
  rw [preimage,size]
  split <;> decide

theorem record_inj {a b : Setup} {i : Fin 6} (eq : record a i = record b i) :
    a i = b i := by
  have cols := List.append_cancel_left (List.append_cancel_left eq)
  exact (layout i).injective (array_inj limb_len limb_inj cols)

theorem same {a b : Setup} {i : Fin 6} {x y : Bytes}
    (eq : record a i ++ x = record b i ++ y) : a i = b i ∧ x = y := by
  obtain ⟨h,h'⟩ := List.append_inj eq ((record_len _ _).trans (record_len _ _).symm)
  exact ⟨record_inj h,h'⟩

theorem injective : Function.Injective bytes := by
  intro a b eq
  have h := congrFun eq false
  have k := congrFun eq true
  simp only [bytes,List.append_assoc] at h k
  obtain ⟨h₀,h₁⟩ := same (List.append_cancel_left h)
  obtain ⟨h₂,h'⟩ := same (List.append_cancel_left k)
  obtain ⟨h₃,h''⟩ := same h'
  obtain ⟨h₄,h₅⟩ := same h''
  funext i
  fin_cases i
  · exact h₀
  · exact record_inj h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact record_inj h₅

end Parameters

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
