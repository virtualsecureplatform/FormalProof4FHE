module
public import FormalProof4FHE.HasteBoots.HayateSwitchTablesRead
public import FormalProof4FHE.HasteBoots.WhirPlanRange
public import FormalProof4FHE.HasteBoots.WhirVirtualNTT
public import FormalProof4FHE.HasteBoots.NativeGoldTwiddleIndex
public import FormalProof4FHE.HasteBoots.HayateSwitchOrbitIndex
public import FormalProof4FHE.HasteBoots.HayateKeyTransform

@[expose] public section
/-! Goldilocks tables used in the WHIR cyclic FFT. The root search is
checked down to the last plan of size 32, including the root of the
32-point scalar fallback. -/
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
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTGoldTable (newTable)
abbrev PlanTable := ConcreteNTTGoldTable.Table
abbrev Cache := ConcreteNTTGoldCache.State
open ConcreteNTTGoldCache (Valid getTable)
open ConcreteNTTCacheLookup (lookup)
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
abbrev F := Goldilocks
abbrev Row := ℕ → F


def root : ℕ → ℕ
  | 4 => 70368744161280
  | 5 => 549755813888
  | 6 => 17870292113338400769
  | 7 => 13797081185216407910
  | 8 => 1803076106186727246
  | 9 => 11353340290879379826
  | 10 => 455906449640507599
  | 11 => 17492915097719143606
  | 12 => 1532612707718625687
  | 13 => 16207902636198568418
  | 14 => 17776499369601055404
  | 15 => 6115771955107415310
  | 16 => 12380578893860276750
  | 17 => 9306717745644682924
  | 18 => 18146160046829613826
  | 19 => 3511170319078647661
  | _ => 0

def generator (n : ℕ) : F := root (n-1)

theorem searched (lo : 4 ≤ d) (hi : d ≤ 19) :
    ConcreteNTTWordRootConstruction.construct goldilocksModulus d = .root (root d) := by
  interval_cases d <;> decide +kernel

theorem table_root {t : PlanTable} (lo : 4 ≤ d) (hi : d ≤ 19) (h : newTable d = .created t) :
    t.root.val = root d :=
  ConcreteNTTGoldTable.root_from_search _ _ _ h (searched lo hi)

theorem primitive (lo : 4 ≤ d) (hi : d ≤ 19) :
    IsPrimitiveRoot (generator (d+1)) (2^(d+1)) := by
  obtain ⟨t,h⟩ := WhirPlanRange.tables _ lo (by omega)
  change IsPrimitiveRoot (root d : F) _
  rw [← table_root lo hi h]
  exact ConcreteNTTGoldTable.root_primitive _ _ h

theorem square (lo : 5 ≤ d) (hi : d ≤ 19) : generator (d+1) ^ 2 = generator d := by
  interval_cases d
  · change (549755813888 : ZMod 18446744069414584321)^2 = 70368744161280
    reduce_mod_char
  · change (17870292113338400769 : ZMod 18446744069414584321)^2 = 549755813888
    reduce_mod_char
  · change (13797081185216407910 : ZMod 18446744069414584321)^2 = 17870292113338400769
    reduce_mod_char
  · change (1803076106186727246 : ZMod 18446744069414584321)^2 = 13797081185216407910
    reduce_mod_char
  · change (11353340290879379826 : ZMod 18446744069414584321)^2 = 1803076106186727246
    reduce_mod_char
  · change (455906449640507599 : ZMod 18446744069414584321)^2 = 11353340290879379826
    reduce_mod_char
  · change (17492915097719143606 : ZMod 18446744069414584321)^2 = 455906449640507599
    reduce_mod_char
  · change (1532612707718625687 : ZMod 18446744069414584321)^2 = 17492915097719143606
    reduce_mod_char
  · change (16207902636198568418 : ZMod 18446744069414584321)^2 = 1532612707718625687
    reduce_mod_char
  · change (17776499369601055404 : ZMod 18446744069414584321)^2 = 16207902636198568418
    reduce_mod_char
  · change (6115771955107415310 : ZMod 18446744069414584321)^2 = 17776499369601055404
    reduce_mod_char
  · change (12380578893860276750 : ZMod 18446744069414584321)^2 = 6115771955107415310
    reduce_mod_char
  · change (9306717745644682924 : ZMod 18446744069414584321)^2 = 12380578893860276750
    reduce_mod_char
  · change (18146160046829613826 : ZMod 18446744069414584321)^2 = 9306717745644682924
    reduce_mod_char
  · change (3511170319078647661 : ZMod 18446744069414584321)^2 = 18146160046829613826
    reduce_mod_char

theorem stage_root (i : Fin 6) : generator (stage i).N.log2 = liveRoots i := by
  fin_cases i <;> rfl


attribute [local irreducible] newTable

def fetch (s : Cache) (d : ℕ) : Option PlanTable :=
  (Plans.Tables.get true s d).map Prod.fst

attribute [local irreducible] Plans.Tables.get

theorem total (lo : 4 ≤ d) (hi : d ≤ 19) (s : Cache) :
    ∃ t u, getTable d s = .success t u := by
  obtain ⟨t,h⟩ := WhirPlanRange.tables _ lo (by omega)
  unfold getTable
  cases eq : lookup s.tables d with
  | some t => exact ⟨_,_,rfl⟩
  | none =>
    simp only [ConcreteNTTGoldCache.initTable,eq,ConcreteNTTGoldCache.publish,h,
      ConcreteNTTCacheLookup.append_new _ _ _ eq]
    exact ⟨_,_,rfl⟩

theorem fetched (lo : 4 ≤ d) (hi : d ≤ 19) (s : Cache) (h : ConcreteNTTGoldCache.Valid s) :
    ∃ t, fetch s d = some t ∧ newTable d = .created t ∧ t.root.val = root d := by
  obtain ⟨t,u,run⟩ := total lo hi s
  have built := (ConcreteNTTGoldCache.getTable_post _ _ _ h _ run).2
  have hs := (Plans.Tables.get_iff true s d (by omega) t u).mpr run
  exact ⟨t,by rw [fetch,hs]; rfl,built,table_root lo hi built⟩

theorem independent (lo : 4 ≤ d) (hi : d ≤ 19)
    (m : ConcreteNTTGoldCacheRCU.Machine) (h : ConcreteNTTGoldCacheRCU.Reachable m) :
    fetch m.current d = fetch {} d := by
  obtain ⟨t,h₁,h₂,_⟩ := fetched lo hi _ (ConcreteNTTGoldCacheRCU.reachable_valid _ h).cache
  obtain ⟨t',h₃,h₄,_⟩ := fetched lo hi _ ConcreteNTTGoldCache.empty_valid
  rw [h₁,h₃,ConcreteNTTGoldTable.Outcome.created.inj (h₂.symm.trans h₄)]

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
