module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGroupSlice

@[expose] public section
/-! Bind the native BR registry to the verifier's reconstructed columns. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeGroupBinding
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeRegistry (main left witnessRows evaluationKey flags symbols key_row)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeGroups (tag fields roots)
open WhirHonestNativeGroupSlice (index slice bytes)
open WhirHonestNativeSymbols (Source opened mask polys)
open WhirTableSlots (Valid)
open WhirTableRows (concatenate)
open WhirLiftCache (column)
open WhirHonestCompleteColumns (Bound desc)
open WhirHonestCompleteTables (src)
open WhirHonestTree (root layer)
open WhirTableWire (Layout layout)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (w : World) (lc : Digest)
    (a : Source 186)

structure Matches : Prop where
  data : a.rows = rows t x y
  tails : a.tails = 0

theorem layers (h : Matches t x y a) (j : Fin 3) :
    root w (column lc) (slice a j) 19 = roots t x y w lc j := by
  fin_cases j
  · have eq : slice a 0 = symbols (witnessRows t x y) := by
      funext b k l
      unfold slice symbols
      rw [h.data,h.tails]
      have e : index 0 k = (⟨k.val,by have : k.val < 84 := k.isLt; omega⟩ : Fin 186) :=
        Fin.ext (Nat.zero_add _)
      rw [e]
      rfl
    exact congrArg (fun f => root w (column lc) f 19) eq
  · have eq : slice a 1 = symbols (evaluationKey t) := by
      funext b k l
      unfold slice symbols
      rw [h.data,h.tails,show rows t x y (index 1 k) = evaluationKey t k from key_row t x y k]
      rfl
    exact congrArg (fun f => root w (column lc) f 19) eq
  · have eq : slice a 2 = symbols (flags t x y) := by
      funext b k l
      unfold slice symbols
      rw [h.data,h.tails]
      rfl
    exact congrArg (fun f => root w (column lc) f 19) eq

variable (v : Valid (main t x y w lc) (2^39))
local notation "T" => main t x y w lc

def make : Layout 41 186 := ⟨T,2^39,v,left.total⟩
local notation "L" => make t x y w lc v

theorem commitments (h : Matches t x y a) :
    (L).tables.desc = desc (layout L) (src L (opened a left) (mask a)) w := by
  funext i
  have eq : layer w (column lc) (concatenate T v (opened a left) i) =
      layer w (column lc) (slice a (tag i)) := by
    funext b
    unfold layer
    exact congrArg (WhirHonestTree.digest w) (WhirHonestNativeGroupSlice.bytes a t x y w lc v i b)
  have same : root w (column lc) (concatenate T v (opened a left) i) 19 =
      ((T).desc i).tree := by
    rw [(fields t x y w lc i).1,← layers t x y w lc a h,root,root,eq]
  exact congrArg (fun d => WhirMultiProof.Descriptor.mk d ((T).desc i).slot
    ((T).desc i).count) same.symm

theorem boundRoots (h : Matches t x y a) :
    Bound (layout L) (src L (opened a left) (mask a)) w := by
  intro i
  rw [← commitments t x y w lc a v h]
  rfl
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeGroupBinding
