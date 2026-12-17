module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMinePrefix
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGroupPacket

@[expose] public section
/-! Open the lifted key-switch rows selected by the prelude. The small native
commitments and the main lifted commitments use different encodings. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSwitchPacket
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeRegistry (smallRows right)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeOpenings (Assigned)
open WhirHonestNativeContext (payload)
open WhirAuxFork (Parent)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeBlinding (Blinding)
open WhirHonestNativeUnmask (source)
open WhirHonestNativeVeilReader (input setRow copy)
open WhirHonestNativeSymbols (Source polys mask opened)
open WhirHonestNativeSide (row)
open WhirHonestCompleteTables (src)
open WhirHonestCompleteSchedule (mine bounded)
open WhirHonestCompleteSupply (covered fits)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestNativeMinePrefix (log covers)
open WhirTableWire (layout)
open WhirStageReader (Spec Message read pre)
open WhirMainInner (Readers)
open WhirOtp (Memory)
open OracleProgram (Program)
noncomputable section

structure Packet where
  p : ℕ
  cfg : Spec p 25
  msg : Message cfg
  mem : Memory

variable (t : Trusted) (x y : Ciphertext 728) (rc : Digest)
    {S R : Type} {q g : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (fuel : ℕ) (v : Blinding 25) (z : Packet)

def data := source v (smallRows t x y) z.mem (read z.cfg pr (pre z.cfg z.msg))
def cfg := setRow z.cfg (input v z.mem pr z.cfg)
def msg : Message (cfg pr v z) := copy z.cfg (input v z.mem pr z.cfg) z.msg
local notation "A" => data t x y pr v z
local notation "C" => cfg pr v z
local notation "M" => msg pr v z
local notation "L" => WhirHonestNativeTables.make right 0 rc (opened A right)

def search := mine pr grind base rc fuel C M (layout L) (src L (opened A right) (mask A))
  (row C M A)

theorem limit (w : World) (small : fuel ≤ 64) :
    cost (search t x y rc pr grind base fuel v z) w ≤ 2^29 :=
  (bounded pr grind base rc fuel C M (layout L) (src L (opened A right) (mask A))
    (row C M A) w).trans (fits _ _ small grind)

variable (w : World)
local notation "H" => WhirHonestNativeTables.make right w rc (opened A right)

theorem real :
    mine pr grind base rc fuel C M (layout H) (src H (opened A right) (mask A)) (row C M A) =
      search t x y rc pr grind base fuel v z :=
  WhirHonestNativeGroupSchedule.equal pr grind base rc fuel C M (polys A)
    (layout H) (src H (opened A right) (mask A)) (layout L) (src L (opened A right) (mask A))
    (WhirHonestNativeRead.stored A right w rc)
    (WhirHonestNativeRead.stored A right 0 rc) (row C M A)

variable (pick : Program Packet)
local notation "P" => search t x y rc pr grind base fuel v

theorem included (small : fuel ≤ 64) (hp : cost pick w ≤ 2^46) (chosen : value pick w = z) :
    covered pr grind base rc fuel C M (layout H) (src H (opened A right) (mask A))
      (row C M A) w (log pick P w) := by
  unfold covered
  rw [real]
  subst z
  exact covers pick P w hp (limit t x y rc pr grind base fuel v _ w small)

def Ready := Assigned pr z.mem v (smallRows t x y) z.cfg z.msg (input v z.mem pr z.cfg)

def opening := WhirHonestNativeSide.side pr grind base rc fuel C M w A right (payload (H).tables)

def Pass := ∀ parent : Parent, WhirGroundQueries.answer
    (WhirMainWire.verify rc fuel pr grind base C M _
      (WhirTableInput.payload (opening t x y rc pr grind base fuel v z w) 25 (by decide) parent))
    w = some ()

theorem run (pos : 0 < fuel) (small : fuel ≤ 64)
    (hp : cost pick w ≤ 2^46) (chosen : value pick w = z)
    (h : Ready t x y pr v z) (safe : WhirHonestCompleteClear.Safe pr fuel w (log pick P w))
    (good : WhirHonestMining.Good g 267 w) :
    Pass t x y rc pr grind base fuel v z w := by
  intro parent
  have sub := included t x y rc pr grind base fuel v z w pick small hp chosen
  have gen := WhirHonestNativeSide.generated pr grind base rc fuel C M w A right
    (payload (H).tables) parent _ h sub
  exact WhirHonestCompleteSupply.accepted _ _ _ _ _ _ _ _ _ _ _ pos safe good
    (WhirHonestCompleteConstruct.installed _ _ _ _ _ _ _ _ _ _ _ (by decide) gen)
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSwitchPacket
