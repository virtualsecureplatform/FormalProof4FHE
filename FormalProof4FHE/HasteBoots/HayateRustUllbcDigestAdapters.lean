module
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcDigestAdapters
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedReplay

@[expose] public section
/-!
# Execute the generated Digest512 adapters on the actual caller image
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcDigestAdapters

open HayateRustSource (digestView digestEqual)
open HayateRustUllbc (Body BasicBlock End Invocation)
open HayateRustUllbcHeap (Address Datum Heap)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcMirror (image Mirror)
open HayateRustUllbcRelocate (value address pop push map_eq)
open HayateRustUllbcRawImage (loadFrame)
open HayateRustUllbcHashState (Bytes Output encode digest message message_iff)
open HayateRustUllbcCall (invoke Service Reply Request)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {a b : Address} {mem after : Heap} {x y : Output} {v : Datum}
    {xs ys : Bytes} {fn : Body} {j : Nat}
/-- The generated adapters have direct returns and a single direct
    array comparison. They use the regular entry image and move rules. -/
def initial (fn : Body) (mem : Heap) (vs : List Datum) : Heap :=
  loadFrame fn.arity (image mem vs)

def bodyAt (fn : Body) (j : Nat) :=
  fn.blocks.find? (fun bb => bb.number == j)

def straight (fn : Body) (j : Nat) (mem : Heap) : Option Datum := do
  let bb ← bodyAt fn j
  let .ret := bb.exit | none
  let after ← bb.body.foldlM step mem
  return value pop (after (.localSlot 0))

def view (mem : Heap) (vs : List Datum) :=
  straight digestView 0 (initial digestView mem vs)

def field (a : Address) := Address.field a (.adt 5 none) 0

theorem as_ref (mem : Heap) (a : Address) :
    view mem [.pointer a none] = some (.pointer (field a) (some 64)) := by
  exact congrArg some (HayateRustUllbcRelocate.back (.pointer (field a) (some 64)))

theorem fields (x : Output) :
    digest x = .data 5 none [.array (encode (List.ofFn x))] := by
  simp only [digest,encode,List.map_ofFn]
  rfl

theorem bytes (got : a.load mem = some (digest x)) :
    message mem (field a) 64 = some (List.ofFn x) := by
  apply message_iff.mpr
  have h : (field a).load mem = some (.array (encode (List.ofFn x))) := by
    rw [field,Address.load,got,fields]
    rfl
  rw [Address.load,h]
  change (if 64 ≤ (encode (List.ofFn x)).length then
    some (Datum.array ((encode (List.ofFn x)).take 64)) else none) = _
  have len : (encode (List.ofFn x)).length = 64 := by rw [encode,List.length_map,List.length_ofFn]
  rw [ite_eq_left (by omega),List.take_of_length_le (by omega)]
/-- The derived implementation of PartialEq calls the standard
    array comparison with two references to its only field. -/
def arrays : Service := fun mem req => do
  let .direct 2116 := req.func | none
  let [.pointer a none,.pointer b none] := req.values | none
  let xs ← message mem a 64
  let ys ← message mem b 64
  return ⟨.bits (decide (xs = ys)).toNat,[]⟩

def equal (mem : Heap) (vs : List Datum) : Option Datum := do
  let bb ← bodyAt digestEqual 0
  let .call inv j _ := bb.exit | none
  let pre ← bb.body.foldlM step (initial digestEqual mem vs)
  let (_,post) ← invoke arrays pre inv
  straight digestEqual j post

def ptr (a : Address) := Datum.pointer (address push (field a)) none

theorem moved_bytes (im : Mirror mem after) (got : a.load mem = some (digest x)) :
    message after (address push (field a)) 64 = some (List.ofFn x) := by
  have eq := im.load (.slice (field a) 64)
  rw [message_iff.mp (bytes got)] at eq
  apply message_iff.mpr
  rw [HayateRustUllbcRelocate.address] at eq
  rw [eq]
  simp only [Option.map_some,value,map_eq,encode,List.map_map]
  rfl

def compareAt (mem : Heap) (a b : Address) (inv : Invocation) (pre : Heap) :=
  HayateRustUllbcCall.prepare pre inv =
    some (⟨inv,.direct 2116,[ptr a,ptr b]⟩,mem)

def call : Invocation :=
  ⟨.slot 0 2098,.direct 2116 "core::array::equality::impl::eq",
    [.move (.slot 3 58676),.move (.slot 4 58677)]⟩

theorem evaluated (mem : Heap) (a b : Address) :
    ∃ pre after, compareAt after a b call pre ∧ Mirror mem after ∧
      equal mem [.pointer a none,.pointer b none] =
        (invoke arrays pre call).bind fun pair => straight digestEqual 2 pair.2 := by
  let start := initial digestEqual mem [.pointer a none,.pointer b none]
  let put := HayateRustUllbcStore.replace
  let frame := put start (.localSlot 0) .vacant
  let l := put (put frame (.localSlot 3) .vacant) (.localSlot 3) (ptr a)
  let pre := put (put l (.localSlot 4) .vacant) (.localSlot 4) (ptr b)
  let after := put (put pre (.localSlot 3) .vacant) (.localSlot 4) .vacant
  refine ⟨pre,after,rfl,?_,rfl⟩
  intro q
  have h : after (push q) = value push (mem (pop (push q))) := by cases q <;> rfl
  rw [h,HayateRustUllbcRelocate.pop_push]
theorem compared (ha : a.load mem = some (digest x)) (hb : b.load mem = some (digest y)) :
    equal mem [.pointer a none,.pointer b none] =
      some (.bits (decide (x = y)).toNat) := by
  obtain ⟨pre,after,read,im,eq⟩ := evaluated mem a b
  unfold compareAt at read
  have reply : HayateRustUllbcCall.respond arrays after ⟨call,.direct 2116,[ptr a,ptr b]⟩ =
      some ⟨.bits (decide (x = y)).toNat,[]⟩ := by
    change arrays after ⟨call,.direct 2116,[ptr a,ptr b]⟩ = _
    simp only [arrays,ptr,moved_bytes im ha,moved_bytes im hb,Option.bind_eq_bind,Option.bind_some]
    have same : List.ofFn x = List.ofFn y ↔ x = y := by
      refine ⟨fun h => ?_,fun h => h ▸ rfl⟩
      funext i
      have atI := congrArg (fun zs : Bytes => zs[i.val]?) h
      simpa only [List.getElem?_ofFn,i.isLt,dite_eq_left,Option.some.injEq] using atI
    simp only [same]
    rfl
  rw [eq,invoke,read]
  simp only [Option.bind_eq_bind,Option.bind_some,reply]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcDigestAdapters
