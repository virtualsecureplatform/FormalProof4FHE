module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeIssuance
public import FormalProof4FHE.HasteBoots.WhirHonestNativeReceipts

@[expose] public section
/-! Track the source polynomials and the actual serialized suffix across
the two payload writes. Both branches use the same auxiliary memory. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeVeilPackets
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirStageReader (Spec Package)
open WhirLookupRegistration (Setup)
open WhirHonestEncodedReader (Uses Encoded)
open WhirHonestPackageSampler (Recipe generate left right fill assemble)
open WhirHonestLoop (Run)
open WhirHonestResolved (batch)
open WhirHonestNativeBlinding (Blinding Sent sent suffix)
open WhirHonestNativeUnmask (bank source)
open WhirHonestNativeIssuance (issued initial)
open WhirHonestNativeRows (Issued)
open WhirHonestNativeSymbols (polys)
open WhirOtp (Memory)
noncomputable section

variable {s t : Setup} {n m k pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel : ℕ) (a : Memory) (x : Recipe l z s t n m k)
    (v : Blinding rl) (u : Blinding rr)
    {w : World} {obs : List Observation} {pkg : Package l z s t n m k}

structure Programmed : Prop where
  bl : Uses l (fun _ => bank v (left x).v)
  dr : Uses z (fun _ => bank u (right x).v)
  first : x.br.suffix = suffix v
  second : x.ks.suffix = suffix u

theorem emitted (h : Programmed x v u) (run : Run w (generate pr fuel a x) pkg obs) :
    Sent v _ pkg.left.payload ∧ Sent u _ pkg.right.payload := by
  obtain ⟨out,ok,rfl⟩ := (WhirHonestPackageSampler.exact_run pr fuel a x).mp run
  let p := fill x out
  have eq := WhirHonestPackageWriter.payloads a p (left x) (right x) x.flags
  obtain ⟨xs,ys,br,ks,_⟩ := (WhirHonestStagePair.split pr fuel a x.br x.ks
    (b := p.left.payload) (d := p.right.payload)).mp ok
  unfold assemble
  rw [eq.1,eq.2]
  exact ⟨sent v _ _ pr fuel a x.br w xs h.first br,
    sent u _ _ pr fuel a x.ks w ys h.second ks⟩

def Initialized (pkg : Package l z s t n m k) :=
  (batch pr pkg.left).init = initial v a (batch pr pkg.left) ∧
  (batch pr pkg.right).init = initial u a (batch pr pkg.right)

def Prepared (pkg : Package l z s t n m k) :=
  Issued (polys (source v (left x).v a (batch pr pkg.left))) pr _ pkg.left.payload ∧
  Issued (polys (source u (right x).v a (batch pr pkg.right))) pr _ pkg.right.payload

theorem pair (h : Programmed x v u) (run : Run w (generate pr fuel a x) pkg obs)
    (routes : WhirHonestPackageFields.Routes x)
    (readers : WhirHonestPackageFields.Readers pr fuel pkg obs)
    (init : Initialized pr a v u pkg) : Prepared pr a x v u pkg := by
  have enc := WhirHonestEncodedPackage.encoded pr fuel a x
    (fun _ => bank v (left x).v) (fun _ => bank u (right x).v) h.bl h.dr run
  have stage := WhirHonestPackageFields.stages pr fuel a x run routes readers
  have bytes := emitted pr fuel a x v u h run
  exact ⟨issued v a pr fuel pkg.left (left x) w stage.1 bytes.1 enc.1 init.1,
    issued u a pr fuel pkg.right (right x) w stage.2 bytes.2 enc.2 init.2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeVeilPackets
