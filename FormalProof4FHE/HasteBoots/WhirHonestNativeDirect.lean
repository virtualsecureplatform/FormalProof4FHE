module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeFreeze
public import FormalProof4FHE.HasteBoots.WhirHonestDecoderSound

@[expose] public section
/-! Fix the public plan and the generated arithmetic once for all subsequent direct submissions. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeDirect
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestNativeFreeze (Witness specialize Prepared Left Right transfer)
open WhirFixedAssignment (Fixed)
open WhirHonestNativePublic (Trusted Binding plan message envelope)
open WhirHonestCompleteBinding (Space Envelope)
open WhirHonestCompleteInputs (design triple statement fixed)
open WhirHonestDecoderPublic (Plan parse)
open WhirHonestCompleteDirect (passes)
open WhirHonestStreamProfile (profile)
open WhirHonestHeader (Header)
open WhirHonestLayout (standalone)
open WhirHonestBranches (br ks)
open WhirPbsRows (Ciphertext)
open WhirPbsHonest (Wiring)
open WhirOtp (Memory)
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirGoldFour (K)
open OracleProgram (Program)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (c : Case) (a : Memory)

abbrev request := statement (plan t c x y a) x y

structure Instance where
  wiring : Digest → Wiring c.m 1024
  space : Space (design (plan t c x y a) x y a wiring) (message t c x y a)
  left : Left (fixed (plan t c x y a) x y a wiring space)
  right : Right (fixed (plan t c x y a) x y a wiring space)
  pre : ∀ z, Prepared (fixed (plan t c x y a) x y a wiring space) z left right

variable (i : Instance t x y c a)

abbrev verifier := design (plan t c x y a) x y a i.wiring
abbrev data := fixed (plan t c x y a) x y a i.wiring i.space

def bind (b : Binding) : Envelope (verifier t x y c a i) (message t c x y a) :=
  let e := envelope t c x y a b
  ⟨e.src,e.count,e.fits⟩

def accepts (b : Binding) (h : Header) (v : ℕ → K) :=
  passes (verifier t x y c a i) (message t c x y a) i.space (bind t x y c a i b) h standalone a
    (br (data t x y c a i) i.left) (ks (data t x y c a i) i.right) v

theorem completeness (b : Binding) (h : Header) (v : ℕ → K) (fuel : c.fuel = 9) (dim : c.k = 11) :
    law {w | ¬ accepts t x y c a i b h v w} ≤ 1 / 2^128 := by
  apply WhirHonestCompleteTrue.direct (plan t c x y a) x y a i.wiring i.space
    (bind t x y c a i b) h i.left i.right v
  · exact ⟨fuel.ge,fuel.le.trans (by decide),dim.le.trans (by decide)⟩
  · intro w
    exact ⟨(i.pre _).template,(i.pre _).messages⟩

local notation "P" => verifier t x y c a i

theorem sound (n : c.n = 2^22) (q : Program (WhirHonestParentSubmission.Submission (profile c))) :
    law (WhirHonestParentSubmission.forged (profile c) (parse P) c.fuel q) ≤ 1 / 2^80 :=
  WhirHonestDecoderSound.direct P q (n.le.trans (by decide))

theorem checked (n : c.n = 2^22) {X : Type} (q : Program X)
    (route : X → WhirHonestStreamDesign.Request) :
    law (WhirHonestParentChecked.forged (profile c) (parse P) c.fuel q route) ≤ 1 / 2^80 :=
  WhirHonestDecoderSound.sound P q route (n.le.trans (by decide))

def construct (u : Fixed) (seed : Witness u)
    (eq : u.claim = request t x y u.base u.aux) :
    Instance t x y (specialize u seed.parent).base u.aux := by
  cases u with
  | mk c0 claim aux wiring room free =>
    change claim = request t x y c0 aux at eq
    subst claim
    exact ⟨fun _ => wiring (WhirRootRegistration.root seed.parent),
      ⟨fun _ => room _,fun _ => free _⟩,seed.left,seed.right,
      transfer _ seed.parent seed.left seed.right seed.prepared⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeDirect
