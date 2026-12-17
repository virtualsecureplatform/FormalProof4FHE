module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskResult

@[expose] public section
/-! The honest sender returns the populated request with its generated response wire. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSend
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeRegistry (main)
open WhirStageReader (Spec Package)
open WhirLookupRegistration (Setup)
open WhirHonestNativeMaskInputs (request)
open WhirHonestStreamDesign (Request)
noncomputable section

open WhirHonestNativeBoundPlan (recordHeader)
open WhirHonestNativeRoute (publicDecoder)
open WhirHonestNativeResult (Roots)

open WhirHonestNativeMaskSubmit (Correct generate)
open WhirHonestNativeMaskProver (populated Conditional)
open WhirHonestNativeDispatch (fill)
open WhirHonestNativeSeed (Recipe)
open WhirHonestNativeConfig (build)
open WhirHonestHeader (Header)
open WhirHonestStreamProfile (profile)
open WhirHonestParentChecked (accepted)
open WhirGoldFour (K)
open scoped Classical

variable (t : Trusted) (x y : Ciphertext 728)

def submit (r : Recipe) (w : World) (h : Header) (mask : ℕ → K) : Option Request :=
  (generate t x y r w h mask).map (fill (setup t x y r) h)

theorem returned (r : Recipe) (w : World) (h : Header) (mask : ℕ → K)
    (parse : Input → Option WhirPbsCase.Request) (ok : Correct t x y r w h mask parse)
    (q : Request) (eq : submit t x y r w h mask = some q) :
    accepted (profile r.c) parse r.c.fuel q w := by
  obtain ⟨f,gen,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ok f gen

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

def send : Option Request :=
  if slot : WhirTableSlots.Valid (main t x y w c.lc) (2^39) then
    submit t x y (populated t x y c d e l r a first second bs v u w p slot) w H mask
  else none

private theorem transfer (x y : WhirHonestStreamProfile.Profile)
    (parse : Input → Option WhirPbsCase.Request) (fuel : ℕ) (q : Request)
    (shape : x = y) (same : fuel = 9) (ok : accepted x parse fuel q w) :
    accepted y parse 9 q w := by
  rwa [← shape,← same]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem correct (ok : Conditional t x y c d e l r a first second bs v u w p)
    (q : Request) (eq : send t x y c d e l r a first second bs v u w p rs i mask = some q) :
    accepted (profile (build c d e L R a first second).c) D 9 q w := by
  obtain ⟨slot,all⟩ := ok
  rw [send,dite_eq_left slot] at eq
  have out := returned t x y (populated t x y c d e l r a first second bs v u w p slot)
    w H mask D ((all rs i).2 mask) q eq
  let r₀ := populated t x y c d e l r a first second bs v u w p slot
  let r₁ := build c d e L R a first second
  let common : WhirHonestStreamProfile.Profile :=
    ⟨br b,ks z,c.index,WhirHonestNativeAllocation.equations,WhirHonestNativeAllocation.gates,
      11,by infer_instance,c.pow18,c.profile,c.aux⟩
  have leftEq : profile r₀.c = common := rfl
  have rightEq : profile r₁.c = common := rfl
  exact transfer w (profile r₀.c) (profile r₁.c) D r₀.c.fuel q
    (leftEq.trans rightEq.symm) r₀.fuel out
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSend
