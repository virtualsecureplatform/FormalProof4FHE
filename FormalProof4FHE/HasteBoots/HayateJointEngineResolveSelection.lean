module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveRange

@[expose] public section
/-! Relate captured arrays to one group in slot order. No hypothesis on the validity of a slot digest is used here. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

open HayateRustUllbc
open WhirMultiProof (Raw)
open WhirTableSlots (Tables)
namespace Resolution
variable (H : Wire.Hash) {t i m : ℕ}

structure Selection (t : ℕ) where
  tree : Digest
  table : Fin t → ℕ
  counts : Fin t → Raw
  commit : Fin t → Digest
  offset : Fin t → ℕ
  slot : Fin t → Fin (2^32)
  position : ∀ s, (slot s).val = s.val

namespace Selection
variable (e : Capture) (a : Selection t)

structure Fits : Prop where
  count_lt : ∀ s, a.table s < e.counts.len
  count_at : ∀ s, e.counts.get (a.table s) = .word (a.counts s).val
  root_lt : ∀ s, a.table s < e.roots.len
  root_at : ∀ s, e.roots.get (a.table s) = root (a.commit s)
  fits : ∀ s, a.table s + 1 < 2^64
  offset_lt : ∀ s, a.table s + 1 < e.offsets.len
  low : ∀ s, e.offsets.get (a.table s) = .word (a.offset s)
  high : ∀ s, e.offsets.get (a.table s + 1) = .word (a.offset s + (a.counts s).val)

def tabs := integers (List.ofFn a.table)
def shape : Shape := ⟨e.ctx,a.tree,List.ofFn a.counts⟩
def key := H (groupInput (a.shape e))
def batch := List.ofFn fun s => List.range' (a.offset s) (a.counts s).val
def rows (i : ℕ) := (a.batch.take i).flatten
def cursor (i : ℕ) := loop e a.tree a.tabs (a.key H e) i (a.rows i)
abbrev correct (s : Fin t) := Joint.digest H (a.shape e) (a.slot s) = a.commit s
def remaining (i : ℕ) := ∀ s : Fin t, i ≤ s.val → a.correct H e s
def value := tuple a.tree (integers a.batch.flatten)

theorem length : a.tabs.len = t := List.length_ofFn

theorem step (s : Fin t) :
    a.rows (s.val+1) = a.rows s.val ++ List.range' (a.offset s) (a.counts s).val := by
  have h : s.val < a.batch.length := by simpa only [batch,List.length_ofFn] using s.isLt
  rw [rows,List.take_succ_eq_append_getElem h,List.flatten_append,rows]
  simp [batch]

theorem initial (fit : a.Fits e) :
    (closure H).leads (start e.cell (tuple a.tree a.tabs)) (a.cursor H e 0) := by
  have go := widths_loaded H e a.tree a.tabs
  have widths : selected e.counts.cell a.tabs.cell = DirectoryHash.widths (List.ofFn a.counts) :=
    selected_eq _ a.table _ fit.count_lt fit.count_at
  rw [widths] at go
  exact go.trans ((bound_loaded H e a.tree a.tabs _).trans (entered H e a.tree a.tabs _))

theorem last : (closure H).agrees (a.cursor H e t) (Deferred.ok a.value) () True := by
  have eq := finish H e a.tree a.tabs (a.key H e) a.batch.flatten
  rw [a.length] at eq
  have same : a.rows t = a.batch.flatten := by rw [rows,List.take_of_length_le (by simp [batch])]
  rw [cursor,same]
  exact eq

def judged (s : Fin t) (diff : Bool) :=
  verdict e a.tree a.tabs (a.key H e) s.val (a.table s) (a.rows s.val) diff

theorem compare_slot (fit : a.Fits e) (s : Fin t) :
    (closure H).leads (a.cursor H e s.val) (a.judged H e s (decide (¬a.correct H e s))) := by
  have idx : a.tabs.get s.val = .word (a.table s) := by
    apply ofList_get
    rw [List.getElem?_ofFn,dite_eq_left s.isLt]
  have eq := test_slot H e a.tree a.tabs (a.key H e) (a.table s) (a.rows s.val)
    (a.slot s) _ (fit.root_lt s) (fit.root_at s)
  rw [a.position s] at eq
  exact (more H e a.tree a.tabs (a.key H e) s.val (a.table s) (a.rows s.val)
    (by rw [a.length]; exact s.isLt) idx).trans eq

theorem next_slot (fit : a.Fits e) (s : Fin t) :
    (closure H).leads (a.judged H e s false) (a.cursor H e (s.val+1)) := by
  rw [cursor,a.step s]
  exact extend H e a.tree a.tabs (a.key H e) _ _ _ _ _ (fit.fits s) (fit.offset_lt s)
    (fit.low s) (fit.high s)

end Selection

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
