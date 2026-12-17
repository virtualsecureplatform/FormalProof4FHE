module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskWritten
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteCap

@[expose] public section
/-! A matching arithmetic stage suffices for the public decoder's response rule. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRule
open InputIndexedOracle NativeTranscript
open WhirHonestParentRegistry (Entry data)
open WhirHonestParentReplay (agrees)
open WhirHonestStreamProfile (profile)
open WhirHonestDecoderCase (specialize)
open WhirHonestNativeMaskRows (rows frozen)
open WhirPbsCase (Request build)
open WhirAuxFork (Parent key)
open WhirStageReader (make)
open WhirRootRegistration (packets)
noncomputable section

variable (parse : Input → Option Request) (y : Request) (z : Parent)
local notation "C" => build y

private theorem admission (r : WhirHonestStreamProfile.Profile) (x : Request)
    (shape : profile (build x) = r) (found : parse (key r.d z) = some x) :
    WhirHonestParentSubmission.read r parse z = some ⟨x,shape⟩ := by
  unfold WhirHonestParentSubmission.read
  rw [found]
  simp only [Option.bind_eq_bind,Option.bind_some]
  exact dite_eq_left shape

def entry : Entry (profile y.base) := ⟨specialize y z,
  WhirHonestDecoderCase.shape y.base z _ _ (y.room _) (y.free _)⟩

theorem decoded (found : parse (key y.base.d z) = some (specialize y z)) :
    WhirHonestParentSubmission.read (profile y.base) parse z = some (entry y z) :=
  admission parse z (profile y.base) (specialize y z) (entry y z).shape found

theorem matched (s : Parent → WhirLiftTerminal.Stage y.base.br y.base.ks y.base.n y.base.m y.base.k)
    (found : parse (key y.base.d z) = some (specialize y z))
    (same : make (packets (C).reg z) = s z) :
    ∃ e : Entry (profile y.base), WhirHonestParentSubmission.read (profile y.base) parse z = some e ∧ e.request.claim = y.claim ∧
      agrees (data e) (rows y.base.ctx s) z :=
  ⟨entry y z,decoded parse y z found,rfl,frozen y z s same⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRule
