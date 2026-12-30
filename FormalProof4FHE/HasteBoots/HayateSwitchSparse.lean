module
public import FormalProof4FHE.HasteBoots.HayateSwitchWire

@[expose] public section
/-! Eight-way hashing of sparse nodes. Each lane uses the parent index stored by the sibling grouping pass, including on nonconsecutive paths. -/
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

open WhirMultiProof (node parents group Group Entry)

structure Backend where
  hash : Hash
  eight : List Input → List Digest
  lanes : ∀ xs, xs.length = 8 → eight xs = xs.map hash

namespace Backend
variable (b : Backend)

def groups (xs : List Input) :=
  (Blocks.chunks 7 xs).flatMap fun block =>
    if block.length = 8 then b.eight block else block.map b.hash

theorem groups_eq (xs : List Input) : b.groups xs = xs.map b.hash := by
  have reduce (xs : List Input) :
      (if xs.length = 8 then b.eight xs else xs.map b.hash) = xs.map b.hash := by
    split
    · exact b.lanes _ (by assumption)
    · rfl
  simp only [groups,reduce]
  rw [List.flatMap_def,← List.map_flatten,Blocks.flatten]

def Seen (cache : Cache) (xs : List Input) := ∀ x ∈ xs, cache x = some (b.hash x)

variable {b}
theorem Seen.left {c : Cache} {xs ys : List Input} (h : b.Seen c (xs ++ ys)) :
    b.Seen c xs := fun x hx => h x (List.mem_append_left _ hx)

theorem Seen.right {c : Cache} {xs ys : List Input} (h : b.Seen c (xs ++ ys)) :
    b.Seen c ys := fun x hx => h x (List.mem_append_right _ hx)


variable (b)

def inputs (level : ℕ) (gs : List Group) := gs.map fun g => node level g.1 g.2

def hashLevel (level : ℕ) (gs : List Group) : List Entry :=
  (gs.map Prod.fst).zip (b.groups (inputs level gs))

theorem level_eq {cache : Cache} (level : ℕ) (gs : List Group)
    (seen : b.Seen cache (inputs level gs)) :
    WhirMultiProof.parents cache level gs = some (b.hashLevel level gs) := by
  rw [hashLevel,groups_eq]
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨i,p⟩ := g
    have h := seen _ (List.mem_cons_self)
    have tail := ih (fun x hx => seen x (List.mem_cons_of_mem _ hx))
    simp only [inputs,List.map_cons] at h tail ⊢
    rw [WhirMultiProof.parents,h]
    simp [tail]

def run (root : Digest) : ℕ → ℕ → List Entry → List Digest → Option (List Input)
  | 0,_,xs,aux => if aux = [] ∧ xs = [(0,root)] then some [] else none
  | d+1,l,xs,aux => do
    let (gs,rest) ← group xs aux
    let ys := b.hashLevel (l+1) gs
    let more ← run root d (l+1) ys rest
    return inputs (l+1) gs ++ more

theorem run_ok {cache : Cache} {root : Digest} {d level : ℕ}
    {xs : List Entry} {aux : List Digest} {trace : List Input}
    (accepted : b.run root d level xs aux = some trace) (seen : b.Seen cache trace) :
    WhirMultiProof.run cache root d level xs aux = true := by
  induction d generalizing level xs aux trace with
  | zero =>
    rw [run] at accepted
    split at accepted
    · exact decide_eq_true (by assumption)
    · contradiction
  | succ d ih =>
    cases hg : group xs aux with
    | none => simp [run,hg] at accepted
    | some g =>
      obtain ⟨gs,rest⟩ := g
      cases hm : b.run root d (level+1) (b.hashLevel (level+1) gs) rest with
      | none => simp [run,hg,hm] at accepted
      | some tail =>
        simp [run,hg,hm] at accepted
        subst trace
        simp only [WhirMultiProof.run,hg,b.level_eq _ _ seen.left]
        exact ih hm seen.right

end Backend

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
