module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsIncrementSplit
public import FormalProof4FHE.HasteBoots.NativeGoldBlockCodeBackend
@[expose] public section

/-! The table-root hypothesis of `ConstructedGoldPbsSetupResidual` for the
cache-backed table backend.

Claimed: if the table backend is `NativeGoldBlockCodeBackend.observations` of
a reachable cache machine and it loads a root for size 1024, that root is a
primitive `2^11`-th root. Not claimed: that the runtime table backend of a
standard-entry context is of this form; `Runtime.tables` is an unconstrained
field and the verifier does not check the root it loads. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsTableRoot
open ConstructedGoldPbsIncrementSplit (nttRoot)
open NativeGoldBlockCodeBackend (observations observed_loaded)
open ConcreteNTTGoldCacheRCU (Machine)
open ConcreteNTTCacheLookup (lookup)

theorem observed_primitive (machine : Machine) (reachable : ConcreteNTTGoldCacheRCU.Reachable machine)
    (word : NativeGoldSolinas.Word) (loaded : (observations machine reachable).load 10 = some word) :
    IsPrimitiveRoot (nttRoot (observations machine reachable)) (2^(10+1)) := by
  cases found : lookup machine.current.tables 10 with
  | none =>
      have missing : (observations machine reachable).load 10 = none := by
        simp only [observations]
        split
        · rfl
        · rename_i table cached
          rw [found] at cached
          cases cached
      rw [missing] at loaded
      cases loaded
  | some table =>
      have built := ConcreteNTTGoldCacheRCU.retained_table_origin machine reachable 10 table found
      unfold nttRoot
      rw [observed_loaded machine reachable 10 table found built]
      exact ConcreteNTTGoldTable.root_primitive 10 table built

end FormalProof4FHE.HasteBoots.ConstructedGoldPbsTableRoot
