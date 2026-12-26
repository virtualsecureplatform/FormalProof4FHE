module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMixCommit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMixBound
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
variable (ref : WhirForkPath.Public c.n c.m c.k)
local notation "A" => config c ref
local notation "G" => groups (commits c.ctx p)
def seeded (ctx : Digest) (p : Parent) {k : ℕ} (f : Wire k) : Wire k :=
  {f with groups := groups (commits ctx p), flags := fun _ _ => false}

local notation "Seed" => seeded c.ctx p seed
local notation "Pub" => publicData c.ctx (spec c)

theorem rootGenerator : (A).first.w = generator 17 := rfl

theorem correct {S R : Type} {q g : ℕ} {a : Auxiliary S R q g} {st : Setup}
    (h : Bound a w st) : (put (state0 st) (row0 st)).Correct :=
  initial st.a st.m st.data st.beta st.eta st.inst h.matrix h.claims h.maskValue

theorem boundRef {f : Wire c.k} {o : Output c.k} {log : List Observation}
    (run : Run w (throughEta A w c p s b e Seed m) (f,o) log)
    (valid : WhirRadixRows.Valid (circuit c p) s (WhirPbsWord.memory (circuit c p) s))
    (lookup : Lookups c p s b e)
    (trees : Accepted G o.table →
      Committed w c.ctx o.table (blocks (A).first.w (rows c p s b e) (A).first.half) G) :
    Bound A w (start c p s b e m f o) ∧ WhirStatement.holds c p o := by
  let _ := c.nz
  obtain ⟨fork,slots,same,masked,root⟩ :=
    WhirHonestMasked.replay c.d c.ctx (spec c) p s b e Seed c.fuel w (A).first.w m run
  let fixed := update c.ctx Seed w (A).first.w m (stage Pub p f o.batch o.lin o.fold) o.beta
  have honest := (WhirHonestFork.replay c.d c.ctx (spec c) p s b e fixed c.fuel fork).2
  have opened := WhirHonestFork.opened c.ctx (spec c) p s b e fixed honest valid
    lookup.1 lookup.2.1
  have claim := WhirHonestStatement.statement c p s b e valid lookup o o.batch.rs o.batch.rho o.batch.zs
  rw [WhirHonestCompiled.unchanged c p s b e fixed f o honest] at claim
  refine ⟨⟨opened,WhirClaimWords.computed _ o.beta f.flags,masked,?_,root⟩,claim⟩
  change Committed w c.ctx o.table (blocks (A).first.w (rows c p s b e) (A).first.half) f.groups
  rw [same]
  exact trees slots

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMixBound
