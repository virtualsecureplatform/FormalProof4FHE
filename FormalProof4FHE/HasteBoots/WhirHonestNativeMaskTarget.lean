module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTrace
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSend
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskResult

@[expose] public section
/-! Identify the exact programs needed to cover the sender's last two histories. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTarget
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeRegistry (main)
open WhirStageReader (Spec Package)
open WhirLookupRegistration (Setup)
noncomputable section

open WhirHonestNativeBoundPlan (recordHeader)
open WhirHonestNativeRoute (publicDecoder)
open WhirHonestNativeResult (Roots)

open WhirHonestNativeMaskProver (populated Conditional)
open WhirHonestNativeSeed (Recipe)
open WhirHonestHeader (Header)
open WhirGoldFour (K)
open scoped Classical

variable (t : Trusted) (x y : Ciphertext 728)

open WhirHonestNativeMaskTrace (actual Programs Safe Small small succeeds)
open WhirHonestNativeMaskSend (submit send)
open WhirHonestNativeMaskSubmit (ReadyAt)
open WhirHonestMining (Good)
open WhirHonestNativeAllocation (equations gates)

theorem returns (r : Recipe) (w : World) (h : Header) (mask : ℕ → K)
    (pre : ReadyAt t x y r w h)
    (nonce : Good (if r.c.pow18 then 18 else 17) 267 w)
    (safe : let _ := r.c.nz
            Safe r.c.d r.c.fuel w (actual w h mask t x y r)) :
    submit t x y r w h mask ≠ none := by
  obtain ⟨f,hf⟩ := Option.ne_none_iff_exists'.mp (succeeds w h mask t x y r pre nonce safe)
  unfold submit
  rw [hf]
  exact Option.some_ne_none _

variable (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (v : Blinding 186) (u : Blinding 25) (w : World)
    {s t' : Setup} {n m pl pk : ℕ} {bl : Spec pl 186} {dr : Spec pk 25}
    (p : Package bl dr s t' n m 11)
    (rs : Roots) (i : Fin 32265) (mask : ℕ → K)

local notation "L" => install v l
local notation "R" => install u r
local notation "U" => withHeads c d e L R a first second bs
local notation "D" => publicDecoder t x y c d e L R a first second
local notation "H" => recordHeader t x y U rs i w

abbrev Plan := Programs equations gates 11

def target (slot : WhirTableSlots.Valid (main t x y w c.lc) (2^39)) : Plan :=
  actual w H mask t x y (populated t x y c d e l r a first second bs v u w p slot)

def Matches (z : Plan) :=
  ∀ slot, target t x y c d e l r a first second bs v u w p rs i mask slot = z

theorem sufficient (z : Plan)
    (eq : Matches t x y c d e l r a first second bs v u w p rs i mask z)
    (ok : Conditional t x y c d e l r a first second bs v u w p)
    (nonce : Good (if c.pow18 then 18 else 17) 267 w) :
    Small w z ∧ (Safe c.profile 9 w z →
      send t x y c d e l r a first second bs v u w p rs i mask ≠ none) := by
  obtain ⟨slot,all⟩ := ok
  rw [← eq slot,send,dite_eq_left slot]
  let q := populated t x y c d e l r a first second bs v u w p slot
  exact ⟨small w H mask t x y q,returns t x y q w H mask (all rs i).1 nonce⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskTarget
