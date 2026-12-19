module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMixBound

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMixAttached
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirHonestLayout (standalone info)
open WhirHonestGroups (attach attached)
open WhirNativeFractionInstanceGroups (groups)
open WhirForkCache (commits)
open WhirHonestParent (parent descriptors input)
open WhirOodBinding (Auxiliary put)
open WhirAuxFork (Parent)
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirHonestSource (blocks Rows)
open WhirGroupSlots (Table Accepted Blocks)
open WhirHonestBase (Committed)
open WhirHonestProver (rows)
open WhirHonestHeader (finish Header)
noncomputable section

open WhirHonestCompleteResponse (config)
open WhirHonestProver (throughEta start)
open WhirHonestCompiled (spec)
open WhirHonestLoop (Run)
open WhirHonestStatement (Lookups)
open WhirPbsRelation (circuit)
open WhirForkVerifier (Wire Output stage)
open WhirMultiplicity (publicData)
open WhirHonestReplay (Bound)
open WhirHonestChain (row0 state0 Setup)
open WhirHonestMasked (update)
open WhirHonestInitial (initial)
open WhirConcreteV13Profile (profile)
open WhirMainInner (generator)
open WhirNativeFractionMixCommit (committed)
open WhirHonestSource (mask)
open WhirGateLoop (Batch)
open WhirGroupSlots (Info)
open NativeTranscript (Observation)

variable (w : World) (c : Case) (p : Parent) (s b e : Memory) (seed : Wire c.k)
    (m : ℕ → K)

open WhirNativeFractionMixBound (seeded boundRef correct)
open WhirForkPath (Public)
variable (h : Header) (ref : Public c.n c.m c.k)
local notation "Y" => config c ref
local notation "P" => finish Y standalone w c h s b e
local notation "F" => seeded c.ctx P seed
local notation "T" => start c P s b e m

theorem attached {f : Wire c.k} {o : Output c.k} {log : List Observation}
    (run : Run w (throughEta Y w c P s b e F m) (f,o) log)
    (valid : WhirRadixRows.Valid (circuit c P) s (WhirPbsWord.memory (circuit c P) s))
    (lookup : Lookups c P s b e) :
    Bound Y w (T f o) ∧ WhirStatement.holds c P o := by
  exact boundRef w c P s b e seed m ref run valid lookup (committed Y w c h s b e)

theorem original :
    seeded c.ctx P (WhirHonestParent.seed Y standalone w c s b e) =
      WhirHonestParent.seed Y standalone w c s b e := by
  rw [seeded,WhirNativeFractionMixCommit.installed Y w c h s b e]
  rfl


theorem transferred {u v : Memory} (hb : b = u) (he : e = v)
    {f : Wire c.k} {o : Output c.k} {log : List Observation}
    (run : Run w (throughEta Y w c P s u v F m) (f,o) log)
    (valid : WhirRadixRows.Valid (circuit c P) s (WhirPbsWord.memory (circuit c P) s))
    (lookup : Lookups c P s b e) :
    Bound Y w (start c P s u v m f o) ∧ WhirStatement.holds c P o := by
  subst u v
  exact attached w c s b e seed m h ref run valid lookup

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMixAttached
