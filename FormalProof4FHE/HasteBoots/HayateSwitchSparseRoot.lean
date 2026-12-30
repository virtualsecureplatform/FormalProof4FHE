module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseTruncate

@[expose] public section
/-! The exhausted level range tests the entire remaining auxiliary
stream, the singleton position vector and the singleton root vector.
No supplied suffix is ignored on success. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw Pair Entry Group node single group)
open TranscriptFrame (littleEndian)
open Wire

namespace Merkle
variable {n d width : ℕ}


def finalFrame (pc : ℕ) (root : Digest) (hs : List Digest) (t : List Input) : Frame :=
  ⟨pc,[(2,.custom (.hash root)),(41,.custom (.hashes hs))],t⟩

def Buffer.setAux (b : Buffer) (aux : List Digest) := {b with aux}

theorem leftover (fn : Hashing) (b : Buffer) (root s : Digest) (ss : List Digest)
    (l : ℕ) (t : List Input) :
    Total fn ((b.setAux (s::ss)).outer root l 0 t) 15 (outcome none) :=
  Code.Total.returned (v := .flag false) (s := t) (fun _ => rfl) rfl

theorem root_position (fn : Hashing) (b : Buffer) (root : Digest) (l : ℕ) (t : List Input) :
    Path fn ((b.setAux []).outer root l 0 t) 7
      (finalFrame (if decide (indices b.n b.get = [0]) then 67 else 68) root b.hashes t) := by
  intro mem
  refine ⟨?_,rfl,rfl,rfl,trivial⟩
  let get : ℕ → V := fun i => ([Cell.word 0][i]?).getD .empty
  have eq' : indices 1 get = [0] := by simp [indices,List.ofFn_succ,get,num]
  change (if decide (indices b.n b.get = indices 1 get) then 67 else 68) = _
  rw [eq']
  rfl

theorem root_reject (fn : Hashing) (root : Digest) (hs : List Digest) (t : List Input) :
    Total fn (finalFrame 68 root hs t) 8 (outcome none) :=
  Code.Total.returned (v := .flag false) (s := t) (fun _ => rfl) rfl

theorem root_accept (fn : Hashing) (root : Digest) (hs : List Digest) (t : List Input) :
    Total fn (finalFrame 67 root hs t) 8 (outcome (if hs = [root] then some t else none)) := by
  apply Code.Total.returned (v := .flag (decide (hs = [root]))) (s := t) (fun _ => rfl)
  by_cases same : hs = [root] <;> simp [same,outcome]

theorem finish_empty (fn : Hashing) {b : Buffer} {xs : List Entry} (h : Valid b xs)
    (root : Digest) (l : ℕ) (t : List Input) :
    Total fn ((b.setAux []).outer root l 0 t) 15
      (outcome (if xs = [(0,root)] then some t else none)) := by
  have path := root_position fn b root l t
  rw [h.positions] at path
  by_cases atRoot : xs.map Prod.fst = [0]
  · have iff : xs = [(0,root)] ↔ b.hashes = [root] := by
      rw [h.hashes]
      exact ⟨by rintro rfl; rfl,fun hs => List.zip_of_prod atRoot hs⟩
    simp only [atRoot,decide_true,↓reduceIte] at path
    rw [if_congr iff rfl rfl]
    exact (root_accept fn root b.hashes t).after path (by decide)
  · have bad : xs ≠ [(0,root)] := by rintro rfl; exact atRoot rfl
    simp only [atRoot,decide_false] at path
    rw [ite_eq_right bad]
    exact (root_reject fn root b.hashes t).after path (by decide)

theorem finish (fn : Hashing) (api : Backend) {b : Buffer} {xs : List Entry} (h : Valid b xs)
    (root : Digest) (l : ℕ) (t : List Input) :
    Total fn (b.outer root l 0 t) 15
      (outcome ((api.run root 0 l xs b.aux).map (t ++ ·))) := by
  rw [Backend.run]
  have eq : b = b.setAux b.aux := rfl
  cases ha : b.aux with
  | nil =>
    rw [ha] at eq
    simpa [← eq,apply_ite Option.map] using finish_empty fn h root l t
  | cons s ss =>
    rw [ha] at eq
    simpa [← eq] using leftover fn b root s ss l t

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
