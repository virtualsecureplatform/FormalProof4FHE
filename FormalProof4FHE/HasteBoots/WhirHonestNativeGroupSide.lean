module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGroupBinding

@[expose] public section
/-! Supply grouped main openings with paths deduplicated by the table reader. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeGroupSide
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeRegistry (main left)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeGroupBinding (Matches make commitments boundRoots)
open WhirHonestNativeSymbols (Source polys opened mask read all maskValue)
open WhirHonestNativeRead (recoverAt)
open WhirHonestNativeRows (Stored Issued encoded)
open WhirHonestNativeSide (row batch veil)
open WhirHonestCompleteTables (src)
open WhirHonestCompleteSupply (covered)
open WhirHonestCompletePayload (produce)
open WhirHonestCompleteConstruct (Generated)
open WhirTableInput (Side passes test_iff)
open WhirStageReader (Spec Message)
open WhirTableWire (layout Payload)
open WhirMainInner (Readers)
open WhirAuxFork (Parent)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (w : World) (lc : Digest)
    (a : Source 186) (v : WhirTableSlots.Valid (main t x y w lc) (2^39))
local notation "L" => make t x y w lc v

def shape {n r : ℕ} (l : WhirTableWire.Layout n r) (cap : l.cap = 2^39) :
    WhirHonestNativeTables.Shape n r :=
  ⟨l.tables.rows,l.total,l.valid.nonempty,fun i => ⟨(l.valid.sizes i).1,
    (l.valid.sizes i).2.trans_eq cap⟩⟩

set_option maxRecDepth 4096 in
theorem storedLayout {n r : ℕ} (l : WhirTableWire.Layout n r) (cap : l.cap = 2^39)
    (u : Source r) :
    Stored (polys u) (layout l) (src l (opened u (shape l cap)) (mask u)) := by
  refine ⟨maskValue u,?_⟩
  intro i b k
  obtain ⟨j,d,rfl⟩ := all (shape l cap) i
  have eq := recoverAt l (opened u (shape l cap)) j d b.val
  apply Eq.trans _ (read u (shape l cap) j d b k)
  exact congrArg (fun f : Fin 2 → WhirMultiProof.Raw =>
    WhirPulled.lift (WhirMultiProof.baseValue (f k))) eq

variable {S R : Type} {q g p : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (fuel : ℕ) (cfg : Spec p 186) (msg : Message cfg)
    (fallback : Payload (main t x y w lc))

def side : Side 41 where
  tables := fun _ => main t x y w lc
  cap := 2^39
  data := fun _ => (produce pr grind base lc fuel cfg msg w L (opened a left) (mask a)
    (row cfg msg a) (batch cfg msg a) (veil cfg msg a)).getD fallback

local notation "B" => side t x y w lc a v pr grind base fuel cfg msg fallback

theorem checked (d : Digest) : passes B 186 d = true :=
  (test_iff (main t x y w lc) (2^39) 186).mpr ⟨v,left.total⟩

theorem generated (z : Parent) (log : List Observation)
    (matchRows : Matches t x y a) (h : Issued (polys a) pr cfg msg)
    (sub : covered pr grind base lc fuel cfg msg (layout L) (src L (opened a left) (mask a))
      (row cfg msg a) w log) :
    Generated pr grind base lc fuel cfg msg w log B z := by
  refine ⟨checked t x y w lc a v pr grind base fuel cfg msg fallback _,opened a left,mask a,
    row cfg msg a,batch cfg msg a,veil cfg msg a,fallback,⟨h.suffix,h.pad⟩,?_,?_,sub,rfl⟩
  · exact commitments t x y w lc a v matchRows
  · exact encoded (polys a) (layout L) (src L (opened a left) (mask a)) pr cfg msg w
      (boundRoots t x y w lc a v matchRows) (storedLayout L rfl a) h

open WhirHonestCompleteSchedule (mine)
open WhirSharedMachine (history)

def transcript := (history OracleProgramMachine.step (2^46)
  (mine pr grind base lc fuel cfg msg (layout L) (src L (opened a left) (mask a))
    (row cfg msg a)) w).2

theorem accepted (z : Parent) (matchRows : Matches t x y a) (h : Issued (polys a) pr cfg msg)
    (pos : 0 < fuel) (small : fuel ≤ 64)
    (safe : WhirHonestCompleteClear.Safe pr fuel w
      (transcript t x y w lc a v pr grind base fuel cfg msg))
    (good : WhirHonestMining.Good g 267 w) :
    WhirGroundQueries.answer (WhirMainWire.verify lc fuel pr grind base cfg msg _
      (WhirTableInput.payload B 186 (by decide) z)) w = some () := by
  have sub := WhirHonestCompleteSupply.own pr grind base lc fuel cfg msg (layout L)
    (src L (opened a left) (mask a)) (row cfg msg a) w small
  have gen := generated t x y w lc a v pr grind base fuel cfg msg fallback z _ matchRows h sub
  exact WhirHonestCompleteSupply.accepted _ _ _ _ _ _ _ _ _ _ _ pos safe good
    (WhirHonestCompleteConstruct.installed _ _ _ _ _ _ _ _ _ _ _ (by decide) gen)
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeGroupSide
