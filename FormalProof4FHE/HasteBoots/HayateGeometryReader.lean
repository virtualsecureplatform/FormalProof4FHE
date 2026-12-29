module
public import FormalProof4FHE.HasteBoots.HayateGeometryAnswers
public import FormalProof4FHE.HasteBoots.HayateGeometryBindings
public import FormalProof4FHE.HasteBoots.HayateRegistryReader

@[expose] public section
/-!
# Generating the physical plan inside the reader

The layout and lookup checks apply as soon as the corresponding
frames are present. The decoder may never read a later child. It
uses the same public bindings for the header and the lookup
commitments at a given draw.
-/
namespace FormalProof4FHE.HasteBoots.HayateGeometryReader

open HayateProfiles (Tape)
open HayateHistory (Page)
open HayateNative (Batch)
open HayateReadProducts (Tables Maps Final)
open HayateHadamard (Data)
open HayateMatrix (Source)
open HayateEquality (Track)
open NativeRootMessage (Digest)
open HayateLocations (Version count keyCount)
open HayateGeometry (tables)
open HayateNativeReader (Context)
open HayateGeometryPlans (Header Consistent)
open HayateGeometryBindings (Names Matches)
open HayateLookupRequests (main key)
open scoped Classical
noncomputable section

structure Main (v : Version) (k : ℕ) where
  header : Header (tables v k)
  inner : Digest
  matrix : Digest
  names : Names v k

structure Key (v : Version) (k : ℕ) where
  header : Header (keyCount k)
  matrix : Digest
  names : Names v k

variable {v : Version} {k e : ℕ} {A : Type}

def Main.plan (a : Main v k) (small : k ≤ 1024) : HayateRegistryReader.Rotation (count v k) :=
  ⟨HayateGeometryPlans.rotation v k small a.header,a.inner,a.matrix⟩

def Key.plan (a : Key v k) (small : k ≤ 1024) : HayateRegistryReader.Switch (keyCount k) :=
  ⟨HayateGeometryPlans.switching k small a.header,rfl,a.matrix⟩

def Main.expected (a : Main v k) (e : ℕ) :=
  HayateGeometryBindings.rotation v k e a.header a.matrix a.names

def Key.expected (a : Key v k) (e : ℕ) :=
  HayateGeometryBindings.switching v k e a.header a.matrix a.names

def rotate (e : ℕ) (small : k ≤ 1024) (provide : Context (Main v k × A)) :
    Context (HayateRegistryReader.Rotation (count v k) × A) :=
  fun z l => (provide z l).bind fun a =>
    if Consistent v k (a.1.plan small).rows z ∧
        Matches main (2^e*2^21) 0 z (a.1.expected e) then
      some (a.1.plan small,a.2)
    else none

def switch (e : ℕ) (small : k ≤ 1024) (provide : Context (Key v k × A)) :
    Context (HayateRegistryReader.Switch (keyCount k) × A) :=
  fun z l => (provide z l).bind fun a =>
    if Matches key (k*2^11) 18 z (a.1.expected e) then some (a.1.plan small,a.2) else none

theorem rotated (small : k ≤ 1024) (provide : Context (Main v k × A)) (z : Page) (l : List Tape)
    (b : HayateRegistryReader.Rotation (count v k) × A) :
    rotate e small provide z l = some b ↔
      ∃ a, provide z l = some a ∧ Consistent v k (a.1.plan small).rows z ∧
        Matches main (2^e*2^21) 0 z (a.1.expected e) ∧ (a.1.plan small,a.2) = b := by
  rw [rotate,Option.bind_eq_some_iff]
  apply exists_congr
  intro a
  split <;> simp_all only [Option.some.injEq,reduceCtorEq,and_false,true_and]
  tauto

theorem switched (small : k ≤ 1024) (provide : Context (Key v k × A)) (z : Page) (l : List Tape)
    (b : HayateRegistryReader.Switch (keyCount k) × A) :
    switch e small provide z l = some b ↔
      ∃ a, provide z l = some a ∧ Matches key (k*2^11) 18 z (a.1.expected e) ∧
        (a.1.plan small,a.2) = b := by
  rw [switch,Option.bind_eq_some_iff]
  apply exists_congr
  intro a
  split <;> simp_all

abbrev FusedPlan (b : Batch) := Main .fused b.gates × Data b.rows16 18 17 16 b.pred ×
  (Fin b.gates → Maps b.rows16)
abbrev PrefixPlan (b : Batch) := Main .prefixed b.gates × Data b.rows17 18 17 16 b.pred ×
  Final b.rows17 b.gates b.bits
abbrev KeyPlan (v : Version) (b : Batch) := Key v b.gates ×
  (Fin b.gates → Source b.keyRows 11 (Track.full 8).vars) ×
  Data b.keyRows 11 7 13 b.pred × (Fin b.gates → Tables b.keyRows 11 7)
abbrev One16 := Main .fused 1 × Data 162 18 17 16 0 × Maps 162
abbrev One17 := Main .prefixed 1 × Data 156 18 17 16 0 × Final 156 1 0
abbrev OneKey (v : Version) := Key v 1 × Source 39 11 (Track.full 8).vars ×
  Data 39 11 7 13 0 × Tables 39 11 7

def fused (b : Batch) (provide : Context (FusedPlan b)) : Context (HayateRegistryReader.FusedPlan b) :=
  rotate b.bits b.size provide

def prefixed (b : Batch) (provide : Context (PrefixPlan b)) :
    Context (HayateRegistryReader.PrefixPlan b) :=
  rotate b.bits b.size provide

def keys (b : Batch) (provide : Context (KeyPlan v b)) : Context (HayateRegistryReader.KeyPlan b) :=
  switch b.bits b.size provide

def one16 (provide : Context One16) : Context HayateRegistryReader.One16 :=
  rotate 0 (by decide : 1 ≤ 1024) provide

def one17 (provide : Context One17) : Context HayateRegistryReader.One17 :=
  rotate 0 (by decide : 1 ≤ 1024) provide

def oneKey (provide : Context (OneKey v)) : Context HayateRegistryReader.OneKey :=
  switch 0 (by decide : 1 ≤ 1024) provide

end
end FormalProof4FHE.HasteBoots.HayateGeometryReader
