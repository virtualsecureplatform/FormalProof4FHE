module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupFirst

@[expose] public section
/-!
# Follow the selected group and table fields into the leaf-hashing arguments
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupSelect

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcSlotEffects (intact arguments moved body exit)
open HayateRustUllbcReadOnlyCalls (Quiet keeps)
open HayateRustUllbcGuards (separate avoids follow need)
open HayateRustUllbcSeparate (writing taking)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop dropped later)
open HayateRustUllbcHashState (Output digest Read service Bytes)
open HayateRustUllbcCall (Reply Request prepare prepared)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcGuardMoves (original transferred)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcDigestReturns (Produced library)
open HayateRustUllbcStore (replace root_eq write)
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupLayout
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcGroupFirst (measured)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
variable {eval : Eval} {req : Request} {cur : Heap}
variable {ds : List Output} {msg : Bytes}
variable {addr : Address} {cap len : Nat}
variable {base prior : Heap} {index : Nat}
variable {l : Layout} {changes : List (Nat × Datum)}
    {ty src dst dest arg f q field inner : Nat} {mode : Bool}
def select := tableWorker.ullbc.blocks[1]'(by decide +kernel)
def hashes := tableWorker.ullbc.blocks[2]'(by decide +kernel)
def branch := tableWorker.ullbc.blocks[3]'(by decide +kernel)
def switch := tableWorker.ullbc.blocks[4]'(by decide +kernel)
def payload := tableWorker.ullbc.blocks[5]'(by decide +kernel)
def collect := tableWorker.ullbc.blocks[8]'(by decide +kernel)
def bound := tableWorker.ullbc.blocks[10]'(by decide +kernel)
def checkPath := tableWorker.ullbc.blocks[12]'(by decide +kernel)
def testPath := tableWorker.ullbc.blocks[14]'(by decide +kernel)
def finish := tableWorker.ullbc.blocks[15]'(by decide +kernel)
def done := tableWorker.ullbc.blocks[17]'(by decide +kernel)

def selected (m : Heap) (l : Layout) (k : Nat) :=
  edit m [(48,.pointer l.shift.groups (some l.ng)),(8,.pointer (l.shift.group k) none),
    (6,.vacant),(6,.pointer (l.shift.root k) none),
    (7,.vacant),(7,.pointer (l.shift.members k) none),
    (9,.vacant),(8,.vacant),(13,.vacant),(14,.vacant),(15,.vacant),(16,.vacant)]

def contextCopied (m : Heap) (l : Layout) :=
  edit m [(49,.pointer l.shift.context none),(16,.pointer l.shift.context none),(17,.vacant)]

def columnsCopied (m : Heap) (l : Layout) :=
  edit m [(50,.pointer l.shift.columns (some l.nc)),(17,.pointer l.shift.columns (some l.nc)),
    (18,.vacant)]

def heightsCopied (m : Heap) (l : Layout) :=
  edit m [(51,.pointer l.shift.heights (some l.nh)),(18,.pointer l.shift.heights (some l.nh)),
    (19,.vacant)]

def queryCopied (m : Heap) (l : Layout) :=
  edit m [(19,.bits l.mode),(20,.vacant),(20,.pointer l.shift.queries (some l.nq)),
    (21,.vacant),(21,.bits l.width),(22,.vacant),(23,.vacant),(24,.vacant)]

def withIndex (mem : Heap) (l : Layout) (k : Nat) :=
  replace (edit mem (inputs l k)) (.localSlot 9) (.bits k)

def assembled (mem : Heap) (l : Layout) (k : Nat) :=
  let m := selected (withIndex mem l k) l k
  let result := queryCopied (heightsCopied (columnsCopied (contextCopied m l) l) l) l
  replace result (.localSlot 24) (.pointer (l.shift.members k) none)
theorem assembled_image (outside : Mirror base mem) (l : Layout) (k : Nat) :
    Mirror base (assembled mem l k) :=
  Layout.updated (edited (edited (edited (edited (edited
    (Layout.updated (edited outside _) _ _) _) _) _) _) _) _ _

theorem assembling (ctx : Context base l k mem) (ix : mem (.localSlot 9) = .bits k) :
    select.body.foldlM step mem = some (assembled mem l k) := by
  let m₀ := withIndex mem l k
  let m₁ := selected m₀ l k
  let m₂ := contextCopied m₁ l
  let m₃ := columnsCopied m₂ l
  let m₄ := heightsCopied m₃ l
  have h₀ : Mirror base m₀ := Layout.updated (edited ctx.image _) _ _
  have h₁ : Mirror base m₁ := edited h₀ _
  have h₂ : Mirror base m₂ := edited h₁ _
  have h₃ : Mirror base m₃ := edited h₂ _
  have h₄ : Mirror base m₄ := edited h₃ _
  have loaded : m₀ = mem := by rw [show m₀ = withIndex mem l k from rfl,withIndex,
    ctx.install,overwrite ix]
  have a : step m₀ (copyField 48 85881 2 112058 false) =
      some (replace m₀ (.localSlot 48) (.pointer l.shift.groups (some l.ng))) :=
    copy h₀ ctx.loaded rfl rfl rfl
  have b : step m₁ (copyField 49 83334 1 28361 false) =
      some (replace m₁ (.localSlot 49) (.pointer l.shift.context none)) :=
    copy h₁ ctx.loaded rfl rfl rfl
  have c : step m₂ (copyField 50 56514 3 112059 false) =
      some (replace m₂ (.localSlot 50) (.pointer l.shift.columns (some l.nc))) :=
    copy h₂ ctx.loaded rfl rfl rfl
  have d : step m₃ (copyField 51 56234 5 78043 false) =
      some (replace m₃ (.localSlot 51) (.pointer l.shift.heights (some l.nh))) :=
    copy h₃ ctx.loaded rfl rfl rfl
  have e : step m₄ (copyField 19 2098 6 2098 true) =
      some (replace m₄ (.localSlot 19) (.bits l.mode)) :=
    copy h₄ ctx.loaded rfl rfl rfl
  have seg0 : ((select.body.drop 0).take 12).foldlM step m₀ = some m₁ := by
    change (step m₀ (copyField 48 85881 2 112058 false)).bind _ = _
    rw [a]
    rfl
  have seg1 : ((select.body.drop 12).take 3).foldlM step m₁ = some m₂ := by
    change (step m₁ (copyField 49 83334 1 28361 false)).bind _ = _
    rw [b]
    rfl
  have seg2 : ((select.body.drop 15).take 3).foldlM step m₂ = some m₃ := by
    change (step m₂ (copyField 50 56514 3 112059 false)).bind _ = _
    rw [c]
    let p := replace m₂ (.localSlot 50) (.pointer l.shift.columns (some l.nc))
    have col := reborrow (dst := 17) (dest := 42451) (ty := 56514) (inner := 12115) (word := 827)
      (show p (.localSlot 50) = .pointer l.shift.columns (some l.nc) from rfl)
    change (step p (.assign (.slot 17 42451) (.ref .shared (.deref (.slot 50 56514) 12115)
      (.copy (.metadata (.slot 50 56514) 827))))).bind _ = _
    rw [col]
    rfl
  have seg3 : ((select.body.drop 18).take 3).foldlM step m₃ = some m₄ := by
    change (step m₃ (copyField 51 56234 5 78043 false)).bind _ = _
    rw [d]
    let q := replace m₃ (.localSlot 51) (.pointer l.shift.heights (some l.nh))
    have ht := reborrow (dst := 18) (dest := 49976) (ty := 56234) (inner := 30708) (word := 827)
      (show q (.localSlot 51) = .pointer l.shift.heights (some l.nh) from rfl)
    change (step q (.assign (.slot 18 49976) (.ref .shared (.deref (.slot 51 56234) 30708)
      (.copy (.metadata (.slot 51 56234) 827))))).bind _ = _
    rw [ht]
    rfl
  have seg4 : ((select.body.drop 21).take 9).foldlM step m₄ = some (assembled mem l k) := by
    change (step m₄ (copyField 19 2098 6 2098 true)).bind _ = _
    rw [e]
    let t := replace (replace m₄ (.localSlot 19) (.bits l.mode)) (.localSlot 20) .vacant
    have idx := reborrow (dst := 20) (dest := 49977) (ty := 30710) (inner := 30708) (word := 827)
      (show t (.localSlot 2) = .pointer l.shift.queries (some l.nq) from rfl)
    change (step t (.assign (.slot 20 49977) (.ref .shared (.deref (.slot 2 30710) 30708)
      (.copy (.metadata (.slot 2 30710) 827))))).bind _ = _
    rw [idx]
    rfl
  have plan : select.body = ((select.body.drop 0).take 12) ++
      (((select.body.drop 12).take 3) ++ (((select.body.drop 15).take 3) ++
        (((select.body.drop 18).take 3) ++ (select.body.drop 21).take 9))) := rfl
  conv => lhs; rw [← loaded,plan]
  simp only [List.foldlM_append,seg0,seg1,seg2,seg3,seg4,Option.bind_eq_bind,
    Option.bind_some]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupSelect
