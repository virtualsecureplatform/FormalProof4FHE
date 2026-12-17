module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeAdaptive
public import FormalProof4FHE.HasteBoots.WhirHonestNativeHeaders

@[expose] public section
/-! The first part of the record determines both native headers by exact
replay. No header bytes or extra oracle queries are supplied by the prover. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeChoose
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage seed)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context build)
open WhirHonestNativeHeaders (prepare history kept updated)
open WhirHonestNativeSeed (Recipe setup ready)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeAdaptive (branch)
open WhirHonestProducerPair (generate)
open WhirHonestEncodedRecipe (recipe)
open WhirHonestFourRoots (Roots)
open WhirHonestPhaseReplay (Log log replay recorded)
open WhirHonestAdaptivePlan (value)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open OracleProgram (Program)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (v : Recipe)

def generateFor (rs : Roots) :=
  let p := recipe v.seed
  generate v.c.d v.c.fuel 1 v.aux p v.fields rs p.base.job.layout.plan.left
    p.base.job.layout.plan.right

theorem raw :
    branch (setup t x y v) (ready t x y v) = fun rs => log (generateFor v rs) := rfl

variable (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
local notation "base" => build c d e l r a first second

def pre (rs : Roots) := log (generateFor base rs)
def readBack (rs : Roots) (xs : Log) := replay (prepare c d e l r a first second rs) xs

def choose (data : Roots × Log) : Option Recipe :=
  readBack c d e l r a first second data.1 data.2

private theorem recordEq {A B : Type} (p : Program A) (q : Program B) (w : World)
    (h : (OracleProgram.run p (WhirSharedMachine.shared w)).run.2 =
      (OracleProgram.run q (WhirSharedMachine.shared w)).run.2) :
    replay p (value (log q) w) = value p w := by
  have logEq : value (log q) w = value (log p) w := by
    unfold value log
    rw [WhirPreludeReplay.observed,WhirPreludeReplay.observed,h]
  rw [logEq]
  exact (congrArg Prod.fst (recorded p w)).symm

private theorem explicit (rs : Roots) :
    generateFor base rs = generate c.profile 9 1 a (recipe (seed d e l r first second))
      c.fields rs (plan d e).left (plan d e).right := rfl

private theorem strip {A B : Type} (p : Program A) (f : Log → A → B) (w : World) :
    (OracleProgram.run (WhirLookupRegistration.monitor p f) w).run.2 =
      (OracleProgram.run p w).run.2 :=
  congrArg Prod.snd (WhirLookupRegistration.monitored p w f)

private theorem histories (w : World) (rs : Roots) :
    (OracleProgram.run (prepare c d e l r a first second rs) (WhirSharedMachine.shared w)).run.2 =
    (OracleProgram.run (generateFor base rs) (WhirSharedMachine.shared w)).run.2 := by
  rw [history,explicit]
  unfold WhirHonestGuardedProducer.checked
  exact strip _ _ _

theorem chosen (w : World) (rs : Roots) :
    choose c d e l r a first second (rs,value (pre c d e l r a first second rs) w) =
      value (prepare c d e l r a first second rs) w := by
  dsimp only [choose,readBack,pre]
  exact recordEq (prepare c d e l r a first second rs) (generateFor base rs) w
    (histories c d e l r a first second w rs)

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeChoose
