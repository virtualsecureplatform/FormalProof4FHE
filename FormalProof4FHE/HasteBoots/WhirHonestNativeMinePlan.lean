module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMinePrefix
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGroupPacket

@[expose] public section
/-! Select a stage packet adaptively, then run the prover's mining program.
No commitment from the final world is supplied to the selector. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMinePlan
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeRegistry (main left)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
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
  cfg : Spec p 186
  msg : Message cfg
  mem : Memory

variable (t : Trusted) (x y : Ciphertext 728) (lc : Digest)
    {S R : Type} {q g : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (fuel : ℕ) (v : Blinding 186) (z : Packet)

def data := source v (rows t x y) z.mem (read z.cfg pr (pre z.cfg z.msg))
def cfg := setRow z.cfg (input v z.mem pr z.cfg)
def msg : Message (cfg pr v z) := copy z.cfg (input v z.mem pr z.cfg) z.msg
local notation "A" => data t x y pr v z
local notation "C" => cfg pr v z
local notation "M" => msg pr v z
local notation "L" => WhirHonestNativeTables.make left 0 lc (opened A left)

def search := mine pr grind base lc fuel C M (layout L) (src L (opened A left) (mask A))
  (row C M A)

theorem limit (w : World) (small : fuel ≤ 64) :
    cost (search t x y lc pr grind base fuel v z) w ≤ 2^29 :=
  (bounded pr grind base lc fuel C M (layout L) (src L (opened A left) (mask A))
    (row C M A) w).trans (fits _ _ small grind)

variable (w : World) (valid : WhirTableSlots.Valid (main t x y w lc) (2^39))
local notation "H" => WhirHonestNativeGroupBinding.make t x y w lc valid

theorem real :
    mine pr grind base lc fuel C M (layout H) (src H (opened A left) (mask A)) (row C M A) =
      search t x y lc pr grind base fuel v z :=
  WhirHonestNativeGroupSchedule.equal pr grind base lc fuel C M (polys A)
    (layout H) (src H (opened A left) (mask A)) (layout L) (src L (opened A left) (mask A))
    (WhirHonestNativeGroupSide.storedLayout H rfl A)
    (WhirHonestNativeRead.stored A left 0 lc) (row C M A)

variable (pick : Program Packet)
local notation "P" => search t x y lc pr grind base fuel v

theorem included (small : fuel ≤ 64) (hp : cost pick w ≤ 2^46) (chosen : value pick w = z) :
    covered pr grind base lc fuel C M (layout H) (src H (opened A left) (mask A))
      (row C M A) w (log pick P w) := by
  unfold covered
  rw [real]
  subst z
  exact covers pick P w hp (limit t x y lc pr grind base fuel v _ w small)
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMinePlan
