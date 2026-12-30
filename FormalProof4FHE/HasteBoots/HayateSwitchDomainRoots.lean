module
public import FormalProof4FHE.HasteBoots.HayateSwitchPlanExecute
public import FormalProof4FHE.HasteBoots.WhirPlanRange
public import FormalProof4FHE.HasteBoots.ConcreteNTTGoldCacheRCU
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupNext

@[expose] public section
/-! Evaluate the word-level NTT root search at the six domain sizes, then square once as in WHIR. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Domains
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open Material (V Data ok base)
open ConcreteNTTGoldTable (newTable)
variable (i : Fin 6)

def bits := (stage i).N.log2

def candidate : Fin 6 → ℕ
  | 0 => 16207902636198568418
  | 1 => 17492915097719143606
  | 2 => 17654865857378133588
  | 3 => 9306717745644682924
  | 4 => 17776499369601055404
  | 5 => 1532612707718625687

theorem sizes : 5 ≤ bits i ∧ bits i ≤ 27 ∧ bits i = halfBits i + 1 := by
  fin_cases i <;> decide +kernel

theorem searched :
    ConcreteNTTWordRootConstruction.construct goldilocksModulus (bits i) = .root (candidate i) := by
  fin_cases i <;> decide +kernel

theorem available : ∃ t, newTable (bits i) = .created t :=
  WhirPlanRange.tables _ ((by decide : 4 ≤ 5).trans (sizes i).1) (sizes i).2.1

theorem table_root (t : ConcreteNTTGoldTable.Table) (run : newTable (bits i) = .created t) :
    t.root.val = candidate i :=
  ConcreteNTTGoldTable.root_from_search _ _ _ run (searched i)

theorem squared : (candidate i : Goldilocks)^2 = liveRoots i := by
  fin_cases i
  · change (16207902636198568418 : ZMod 18446744069414584321)^2 = 1532612707718625687
    reduce_mod_char
  · change (17492915097719143606 : ZMod 18446744069414584321)^2 = 455906449640507599
    reduce_mod_char
  · change (17654865857378133588 : ZMod 18446744069414584321)^2 = 3511170319078647661
    reduce_mod_char
  · change (9306717745644682924 : ZMod 18446744069414584321)^2 = 12380578893860276750
    reduce_mod_char
  · change (17776499369601055404 : ZMod 18446744069414584321)^2 = 16207902636198568418
    reduce_mod_char
  · change (1532612707718625687 : ZMod 18446744069414584321)^2 = 17492915097719143606
    reduce_mod_char

open ConcreteNTTGoldCache (getRoot State)
open ConcreteNTTGoldCacheRCU (Reachable reachable_valid)
open ConcreteNTTCacheLookup (lookup)

attribute [local irreducible] newTable Plans.fetch

theorem cache_total (s : State) :
    ∃ r t, getRoot (bits i) s = .success r t := by
  obtain ⟨a,ha⟩ := available i
  unfold getRoot
  cases lookup s.roots (bits i) with
  | some => exact ⟨_,_,rfl⟩
  | none =>
    cases lookup s.tables (bits i) with
    | some => exact ⟨_,_,rfl⟩
    | none =>
      rw [ha]
      exact ⟨_,_,rfl⟩

theorem cached_word (s : State) (valid : ConcreteNTTGoldCache.Valid s) :
    ∃ r t, getRoot (bits i) s = .success r t ∧ ConcreteNTTGoldCache.Valid t ∧ r.val = candidate i := by
  obtain ⟨r,t,h⟩ := cache_total i s
  have post := ConcreteNTTGoldCache.getRoot_post _ _ _ valid r h
  obtain ⟨a,ha,rfl⟩ := post.2.2.2
  exact ⟨_,_,h,post.1,table_root i a ha⟩

theorem loaded (cfg : Plans.Access) (s : State) (valid : ConcreteNTTGoldCache.Valid s) :
    ∃ r t, Plans.fetch cfg s (bits i) = some (.success r t) ∧
      ConcreteNTTGoldCache.Valid t ∧ r.val = candidate i := by
  obtain ⟨r,t,h,post⟩ := cached_word i s valid
  have fit : bits i < 64 := (sizes i).2.1.trans_lt (by decide)
  exact ⟨r,t,(Plans.success_iff cfg s _ fit r t).mpr h,post⟩

def rootAt (cfg : Plans.Access) (s : State) (d : ℕ) : Option Goldilocks :=
  match Plans.fetch cfg s d with
  | some (.success r _) => some (r.val : Goldilocks)
  | _ => none

theorem rootAt_eq (cfg : Plans.Access) (s : State) (valid : ConcreteNTTGoldCache.Valid s) :
    rootAt cfg s (bits i) = some (candidate i : Goldilocks) := by
  obtain ⟨r,t,h,_,hr⟩ := loaded i cfg s valid
  rw [rootAt,h]
  exact congrArg (fun u : ℕ => some (u : Goldilocks)) hr

def lookupRoot := rootAt Plans.fresh

theorem lookup_eq (s : State) (valid : ConcreteNTTGoldCache.Valid s) :
    lookupRoot s (bits i) = some (candidate i : Goldilocks) :=
  rootAt_eq i _ _ valid

theorem cache_independent (m : ConcreteNTTGoldCacheRCU.Machine) (h : Reachable m) :
    lookupRoot m.current (bits i) = lookupRoot {} (bits i) := by
  rw [lookup_eq _ _ (reachable_valid m h).cache,lookup_eq _ _ ConcreteNTTGoldCache.empty_valid]

end Domains

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
