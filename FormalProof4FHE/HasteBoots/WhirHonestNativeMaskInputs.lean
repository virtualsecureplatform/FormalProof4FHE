module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskReuse
public import FormalProof4FHE.HasteBoots.WhirHonestNativePairedCheck

@[expose] public section
/-! Populate a native request with both mask readers and the generated main sides. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskInputs
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
open WhirHonestNativeRoute (withHeads)
open WhirHonestNativeSelect (select)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)
open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeMaskStage (Init put)
open WhirHonestNativeDispatch (fill)
open WhirHonestStreamProfile (profile)
open WhirTableInput (Side)
open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
open WhirHonestNativePairedWire (left right registry)
open WhirHonestNativeVeilReader (input)
open WhirHonestNativeRegistry (main)
open WhirStageReader (Spec Package)
open WhirLookupRegistration (Setup)
open WhirTableInput (groups payload)
open WhirHonestLoop (Run)
open WhirMainStages (bits)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory)
    (bs : Input × Input) (v : Blinding 186) (u : Blinding 25) (w : World)
    {s t' : Setup} {n m pl pk : ℕ} {bl : Spec pl 186} {dr : Spec pk 25}
    (p : Package bl dr s t' n m 11)
    (valid : WhirTableSlots.Valid (main t x y w c.lc) (2^39))
    (h : Header) (body : Wire 11)

local notation "F" => input v a c.profile (WhirHonestNativeMinePlan.Packet.cfg (left p a))
local notation "G" => input u a c.profile (WhirHonestNativeSwitchPacket.Packet.cfg (right p a))
local notation "B" => WhirHonestNativePairedCheck.first t x y c w p a v valid
local notation "K" => WhirHonestNativePairedCheck.second t x y c w p a u
local notation "L" => install v l
local notation "R" => install u r

def request := WhirHonestNativeMaskRequest.send t x y c d e L R a first second bs F G B K h body

local notation "Q" => request t x y c d e l r a first second bs v u w p valid h body

def Admitted := ∃ ok : (Q).table.ready = true,
  WhirHonestStreamEightyGame.rows (Q).table ∧ (Q).install = false ∧
  WhirHonestCompleteSize.Limits Q ok ∧ WhirHonestCompleteIssue.Static Q ok

theorem admitted : Admitted t x y c d e l r a first second bs v u w p valid h body := by
  let conf := WhirHonestNativeMaskRequest.configured c d e L R a first second bs F G B K
  have ok := ready t x y conf
  have size := WhirHonestNativeBounds.limits _ _ (WhirHonestNativeSeed.shape t x y conf)
  exact ⟨ok,size.size,rfl,
    WhirHonestNativeDispatch.limits (setup t x y conf) ok h body size,
    WhirHonestNativeDispatch.stable (setup t x y conf) ok h body (settings t x y conf)⟩

def Filled :=
  Admitted t x y c d e l r a first second bs v u w p valid h body ∧
  (∀ xs, ((Q).table.design.c.l.base xs).init = F xs ∧
         ((Q).table.design.c.z.base xs).init = G xs) ∧
  (Q).table.design.c.left = B ∧ (Q).table.design.c.right = K ∧
  profile (Q).table.design.c = profile (withHeads c d e L R a first second bs).c ∧
  (Q).table.design.claim = (setup t x y (withHeads c d e L R a first second bs)).table.design.claim

theorem filled : Filled t x y c d e l r a first second bs v u w p valid h body := by
  have same := WhirHonestNativeMaskRequest.unchanged t x y c d e L R a first second bs F G B K h body
  have sides := WhirHonestNativeMaskRequest.sides t x y c d e L R a first second bs F G B K h body
  exact ⟨admitted t x y c d e l r a first second bs v u w p valid h body,
    WhirHonestNativeMaskRequest.initialized t x y c d e L R a first second bs F G B K h body,
    sides.1,sides.2,same⟩

def checks := WhirWireAudit.checks _ _ c.pow18 c.profile c.budget 9 (registry p a c.profile v u)
  (groups (Q).table.design.c.left 186 (show 0 < 41 by decide)) (groups (Q).table.design.c.right 25 (show 0 < 25 by decide))
  c.first c.second c.lc c.rc
  (payload (Q).table.design.c.left 186 (show 0 < 41 by decide)) (payload (Q).table.design.c.right 25 (show 0 < 25 by decide))

local notation "U" => withHeads c d e L R a first second bs
def Prepared := ∃ ok : (Q).table.ready = true, WhirHonestNativeJoint.prepared Q ok w

theorem prepared (hit : WhirHonestCompleteCollect.sampled (setup t x y U) (ready t x y U) w) :
    Prepared t x y c d e l r a first second bs v u w p valid h body :=
  ⟨WhirHonestNativeMaskRequest.admitted t x y c d e L R a first second bs F G B K h body,
    WhirHonestNativeMaskReuse.submitted t x y c d e L R a first second bs F G B K w h body hit⟩

def Delivered := ∃ ok : WhirTableSlots.Valid (main t x y w c.lc) (2^39),
  ∀ head proof, Filled t x y c d e l r a first second bs v u w p ok head proof ∧
    Prepared t x y c d e l r a first second bs v u w p ok head proof ∧
    ∀ parent, ∃ obs, Run w
      (checks t x y c d e l r a first second bs v u w p ok head proof parent) () obs ∧ obs.length ≤ 150780

theorem deliver (sample : WhirHonestCompleteCollect.sampled (setup t x y U) (ready t x y U) w)
    (hit : WhirHonestNativePairedCheck.Verified t x y c w p a v u) :
    Delivered t x y c d e l r a first second bs v u w p := by
  obtain ⟨ok,run⟩ := hit
  exact ⟨ok,fun head proof =>
    ⟨filled t x y c d e l r a first second bs v u w p ok head proof,
      prepared t x y c d e l r a first second bs v u w p ok head proof sample,run⟩⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskInputs
