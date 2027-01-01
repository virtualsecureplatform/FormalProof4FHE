module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrepared

@[expose] public section
/-! Adaptive programs for imported Rust operations. Each successful reply must stabilize on sufficiently long byte prefixes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1024
open Filter HayateRustUllbc
open Wire (Bytes)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcResult (Payload)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed.Adaptive (Program thenSome)
open HayateWide (Reads)

namespace MachineCode
namespace Queries
variable {L i j visits fuel depth d n : ℕ} {S X Y : Type} {w : World}
    {x y z : S} {v : X} {b : Y} {lib : Imports S}
    {mem current after post : Heap} {req : Request} {ans : Reply} {pc : Option Nat}
    {raw : BasicBlock} {inv : Invocation} {exit : End} {xs : List Datum}
    {charge : S → ℕ}

abbrev Plan (L : ℕ) (S X : Type) := Program L (Option (X × S))

def pureStep (result : Option (X × S)) : Plan L S X := Program.done result

def sequence (p : Plan L S X) (f : X → S → Plan L S Y) : Plan L S Y :=
  thenSome p fun r => f r.1 r.2

/-- Addresses consulted by one adaptive reader path, in order. -/
def visited {A B : Type} (t : A → B) (key : A → Bytes) : Reads A B X → List Bytes
  | .done _ => []
  | .ask a next => key a :: visited t key (next (t a))

theorem visited_length {A B : Type} (t : A → B) (key : A → Bytes) (q : Reads A B X) :
    (visited t key q).length = q.cost t := by
  induction q <;> simp [visited, Reads.cost, *]

theorem visited_bind {A B : Type} (t : A → B) (key : A → Bytes)
    (q : Reads A B X) (f : X → Reads A B Y) :
    visited t key (q.bind f) = visited t key q ++ visited t key (f (q.result t)) := by
  induction q <;> simp [visited,Reads.bind,Reads.result, *]

/-- Retain ordinary query keys in order. Deferred openings can read
other keys between two ordinary calls. -/
def Extends (track : S → List Bytes) (x y : S) (ks : List Bytes) : Prop :=
  ∃ more, track y = track x ++ more ∧ more.Sublist ks

theorem Extends.refl (track : S → List Bytes) (x : S) (ks : List Bytes) :
    Extends track x x ks := ⟨[],(List.append_nil _).symm,List.nil_sublist _⟩

theorem Extends.trans {first second : List Bytes} {track : S → List Bytes}
    (one : Extends track x y first) (two : Extends track y z second) :
    Extends track x z (first ++ second) := by
  obtain ⟨a,ea,f⟩ := one
  obtain ⟨b,eb,g⟩ := two
  exact ⟨a ++ b,by rw [eb,ea,List.append_assoc],f.append g⟩

variable {track : S → List Bytes}

/-- A successful return at a fixed finite response length. Use a
potential on the state so private calls can be charged compositionally. -/
def Reaches (charge : S → ℕ) (w : World) (d : ℕ) (p : Plan L S X) (x : S) (v : X) (y : S)
    (track : S → List Bytes := fun _ => []) :=
  (p.eval w d).result (table L w) = some (v,y) ∧
    charge x + (p.eval w d).cost (table L w) ≤ charge y ∧
    Extends track x y (visited (table L w) (ByteOracle.bytes L) (p.eval w d))

variable {p : Plan L S X} {next : X → S → Plan L S Y}

theorem pure_return {r : Option (X × S)} (h : r = some (v,x)) :
    Reaches charge w d (pureStep (L := L) r) x v x track := by
  subst r
  exact ⟨rfl,le_rfl,.refl ..⟩

theorem Reaches.sequence (first : Reaches charge w d p x v y track)
    (tail : Reaches charge w d (next v y) y b z track) :
    Reaches charge w d (sequence p next) x b z track := by
  unfold Reaches at *
  simp only [Queries.sequence,thenSome,Program.eval,Program.bind,Reads.result_bind,
    Reads.cost_bind,visited_bind] at first tail ⊢
  rw [first.1]
  exact ⟨tail.1,by rw [← Nat.add_assoc];exact (Nat.add_le_add_right first.2.1 _).trans tail.2.1,
    first.2.2.trans tail.2.2⟩

def Delivers (charge : S → ℕ) (w : World) (p : Plan L S X) (x : S) (v : X) (y : S)
    (track : S → List Bytes := fun _ => []) :=
  ∀ᶠ d in atTop, Reaches charge w d p x v y track

theorem delivers {n : ℕ} (h : p.Gives w (some (v,y)) n) (cost : charge x + n ≤ charge y) :
    Delivers charge w p x v y := by
  filter_upwards [h] with d hd
  exact ⟨hd.1,(Nat.add_le_add_left hd.2 _).trans cost,[],rfl,List.nil_sublist _⟩

theorem Delivers.gives (h : Delivers charge w p x v y track) :
    p.Gives w (some (v,y)) (charge y - charge x) := by
  filter_upwards [h] with d hd
  exact ⟨hd.1,by have := hd.2.1;omega⟩

abbrev Service (L : ℕ) (S : Type) :=
  Nat → Nat → S → Heap → Request → Plan L S Reply
abbrev ChildService (L : ℕ) (S : Type) :=
  Nat → S → Heap → List Datum → Plan L S Reply

/-- Results and drop operations are independent of the oracle.
Only an imported operation can ask for bytes. -/
structure Library (L : ℕ) (S : Type) where
  foreign : Service L S
  payload : Payload
  cleanup : Dispose

structure Implements (charge : S → ℕ) (w : World) (oracle : Library L S)
    (lib : Imports S) (track : S → List Bytes := fun _ => []) : Prop where
  payload : lib.payload = oracle.payload
  cleanup : lib.cleanup = oracle.cleanup
  foreign : ∀ i j x mem req ans y, lib.foreign i j x mem req = some (ans,y) →
    Delivers charge w (oracle.foreign i j x mem req) x ans y track

end Queries

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
