module
public import FormalProof4FHE.HasteBoots.HayatePublicClaim
public import FormalProof4FHE.HasteBoots.HayateLoggedReader
public import FormalProof4FHE.HasteBoots.HayateJointOrder

@[expose] public section
/-!
# Public statement readers for the PQ128 transcript

The only external data for these readers are the selected layout,
batch size and public evaluation key. Each reader inspects the page
and the number of preceding tapes. A borrow trailer is required
only after its scheduled frame. The WHIR context is read from the
active child when the instance appears.
-/
namespace FormalProof4FHE.HasteBoots.HayateStatementReader

open NativeRootMessage (Digest)
open NativeByteCodec (digest)
open HayatePayload (Stream parent child atSlot get found)
open HayateHistory (Page)
open HayateProfiles (Tape)
open HayateSetupBytes (Roots roots)
open HayateLocations (Version)
open HayateStatementWords (Key)
open HayateParentBytes (Primary Secondary direct firstBorrow lastBorrow readMain readKey)
open HayateParentRoots (mainRoots keyRoots)
open HayatePublicClaim (recorded validated repeated)
open HayateCircuit (Claim)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 21000

variable {n : ℕ} {v : Version} {k : ℕ}

def trailer (xs : Stream) (required : Prop) (label : String) (n : ℕ) (fit : n < 2^64) :
    Option (Roots n) :=
  if required then get xs label 0 (roots n fit) id else some 0

theorem trailing (xs : Stream) (required : Prop) (label : String) (fit : n < 2^64) (d : Roots n) :
    trailer xs required label n fit = some d ↔
      if required then atSlot xs label 0 = some ((roots n fit).encode d) else d = 0 := by
  by_cases ready : required
  · simp only [trailer,ready,ite_true,found,id_eq,exists_eq_right]
  simp [trailer,ready,eq_comm]

def context (xs : Stream) (label : String) : Option Digest :=
  match atSlot xs label 0 with
  | none => some 0
  | some bytes => NativeExactCodec.read digest (bytes.take 64)

theorem context_iff (xs : Stream) (label : String) (d : Digest) :
    context xs label = some d ↔
      (atSlot xs label 0 = none ∧ d = 0) ∨
      ∃ rest, atSlot xs label 0 = some (digest.encode d ++ rest) := by
  unfold context
  cases h : atSlot xs label 0 with
  | none => simp [eq_comm]
  | some bytes =>
    simp only [NativeExactCodec.read_iff,reduceCtorEq,false_and,false_or,Option.some.injEq]
    constructor
    · intro ok
      exact ⟨bytes.drop 64, by rw [ok,List.take_append_drop]⟩
    rintro ⟨rest,rfl⟩
    have len : (digest.encode d).length = 64 := List.length_ofFn
    exact (by simpa only [len] using (List.take_left (l₁ := digest.encode d) (l₂ := rest)).symm)

def liftLabel := "HasteBoots LiftWHIR multi-root v3"
def plainLabel := "WHIR shared multi-root instance v2"

def mainHeader (x : Primary v k) (late : Roots 2) (ctx : Digest) : HayateRecordedNames.Main v k :=
  ⟨⟨ctx,mainRoots x late⟩,0,x.1.2.1⟩

def keyHeader (y : Secondary v k) (late : Roots 12) (ctx : Digest) : HayateRecordedNames.Key k :=
  ⟨⟨ctx,keyRoots y late⟩,y.1.1⟩

variable (v k) (small : k ≤ 1024) (key : Key)

def rotation : HayateLoggedReader.Primary v k := fun z l =>
  (readMain v k small (parent z)).bind fun x =>
    if validated x then
      (trailer (parent z) (direct v k ∧ 19 ≤ l.length) firstBorrow 2 (by decide)).bind fun d =>
        (context (child z) liftLabel).bind fun ctx => some (mainHeader x d ctx,recorded key x)
    else none

def switching : HayateLoggedReader.Secondary k := fun z l =>
  (readMain v k small (parent z)).bind fun x =>
    (readKey v k small (parent z)).bind fun y =>
      if validated x ∧ repeated x y then
        (trailer (parent z) (direct v k ∧ 17 ≤ l.length) lastBorrow 12 (by decide)).bind fun d =>
          (context (child z) plainLabel).bind fun ctx => some (keyHeader y d ctx,recorded key x)
      else none

variable (z : Page) (l : List Tape) (c : Claim k)

theorem primary (h : HayateRecordedNames.Main v k) :
    rotation v k small key z l = some (h,c) ↔
    ∃ x d ctx, readMain v k small (parent z) = some x ∧ validated x ∧
      trailer (parent z) (direct v k ∧ 19 ≤ l.length) firstBorrow 2 (by decide) = some d ∧
      context (child z) liftLabel = some ctx ∧ mainHeader x d ctx = h ∧ recorded key x = c := by
  simp only [rotation,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x,hx,e⟩
    split at e
    · next ok =>
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨d,hd,ctx,ec,r⟩ := e
      exact ⟨x,d,ctx,hx,ok,hd,ec,Prod.mk.inj (Option.some.inj r)⟩
    contradiction
  rintro ⟨x,d,ctx,hx,ok,hd,ec,rfl,rfl⟩
  exact ⟨x,hx,by rw [ite_eq_left ok]; simp only [Option.bind_eq_some_iff]; exact ⟨d,hd,ctx,ec,rfl⟩⟩

theorem secondary (h : HayateRecordedNames.Key k) :
    switching v k small key z l = some (h,c) ↔
    ∃ x y d ctx, readMain v k small (parent z) = some x ∧
      readKey v k small (parent z) = some y ∧ validated x ∧ repeated x y ∧
      trailer (parent z) (direct v k ∧ 17 ≤ l.length) lastBorrow 12 (by decide) = some d ∧
      context (child z) plainLabel = some ctx ∧ keyHeader y d ctx = h ∧ recorded key x = c := by
  simp only [switching,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    split at e
    · next ok =>
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨d,hd,ctx,ec,r⟩ := e
      exact ⟨x,y,d,ctx,hx,hy,ok.1,ok.2,hd,ec,Prod.mk.inj (Option.some.inj r)⟩
    contradiction
  rintro ⟨x,y,d,ctx,hx,hy,ok,rep,hd,ec,rfl,rfl⟩
  exact ⟨x,hx,y,hy,by rw [ite_eq_left (And.intro ok rep)]; simp only [Option.bind_eq_some_iff]; exact ⟨d,hd,ctx,ec,rfl⟩⟩

end
end FormalProof4FHE.HasteBoots.HayateStatementReader
