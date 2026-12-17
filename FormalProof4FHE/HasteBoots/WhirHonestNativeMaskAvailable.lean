module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskSubmit

@[expose] public section
/-! The actual mining instance satisfies the arithmetic and lookup prerequisites. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAvailable
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestQuerySchedule (Job)
open WhirHonestCompleteInstalled (target selected)
open WhirHonestCompiledFields (br ks)
open WhirHonestPackageSampler (left right)
open WhirHonestLayout (Layout)
open WhirHonestHeader (Header)
open WhirHonestCompleteResponse (config)
open WhirHonestNativeSelection (edit)
open WhirForkPath (Public)
open WhirForkVerifier (Wire)
noncomputable section

variable (w : World) (u : Fixed) (j : Job u) (ref : Public u.base.n u.base.m u.base.k)
    (l : Layout) (h : Header)
local notation "A" => config u.base ref
local notation "V" => target A l u w j
local notation "X" => selected u w j
local notation "B" => br V (left X)
local notation "D" => ks V (right X)

open WhirHonestNativeMaskIssue (available)

theorem before (f : Wire u.base.k)
    (hit : WhirHonestNativeReady.readyAt A l u w (edit u h f j)) :
    available w u j ref l h := hit

open WhirHonestNativeSeed (Recipe setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirHonestCompleteCollect (base chosen)
open WhirHonestQueryInputs (fixed)
open WhirHonestCompleteResponse (rows)
open WhirHonestNativeMaskBound (Linked)
open WhirHonestNativeDispatch (fill)
open WhirHonestNativeMaskSubmit (updated Correct ReadyAt submit)

variable (t : Trusted) (x y : Ciphertext 728) (r : Recipe)
    (parse : Input → Option WhirPbsCase.Request)
local notation "Q" => setup t x y r
local notation "ok" => ready t x y r
local notation "F" => fixed (base Q ok)
local notation "J" => chosen Q ok w

theorem prepared (f : Wire r.c.k) (link : Linked parse w (fill Q h f) f) :
    ReadyAt t x y r w h := by
  obtain ⟨_,⟨_,pre⟩,_⟩ := link
  apply before w F J (rows r.c) (Q).layout h f
  rw [← updated w Q ok (settings t x y r).first h f]
  exact pre

def Checked := ReadyAt t x y r w h ∧
  ∀ mask, Correct t x y r w h mask parse

theorem checked (links : ∀ f, Linked parse w (fill Q h f) f) :
    Checked w h t x y r parse := by
  let f := WhirHonestParent.seed (config r.c (rows r.c)) (Q).layout w r.c r.aux 0 0
  have pre := prepared w h t x y r parse f (links f)
  exact ⟨pre,fun mask => submit t x y r w h mask parse links pre⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAvailable
