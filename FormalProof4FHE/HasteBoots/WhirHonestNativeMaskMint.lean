module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskAccept

@[expose] public section
/-! Extract an actual proof wire and its bounded response from a successful nonce search. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskMint
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirHonestLayout (Layout)
open WhirHonestHeader (Header finish)
open WhirHonestParent (seed)
open WhirHonestCompleteMine (mine Produced)
open WhirHonestCompleteResponse (config rows response)
open WhirHonestCompiled (spec)
open WhirHonestProver (generate)
open WhirHonestStreamProfile (profile)
open WhirHonestNativeMaskAccept (Answer)
open WhirStageReader (stages)
open WhirRootRegistration (packets)
open WhirForkPath (Public)
open WhirForkVerifier (Wire)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirGroundQueries (answer)
noncomputable section

variable (c : Case) (ref : Public c.n c.m c.k) (l : Layout) (h : Header)
    (a b d : Memory) (v : ℕ → K) (w : World)
local notation "A" => config c ref
local notation "P" => finish A l w c h a b d
local notation "S" => seed A l w c a b d

def proof : Option (Wire c.k) := do
  let ns ← answer (mine A l c h a b d v) w
  let out ← generate A w c P a b d S v ns
  pure out.1

theorem mult (f : Wire c.k) (gen : proof c ref l h a b d v w = some f) :
    f.mult = (spec c P).claims := by
  let _ := c.nz
  unfold proof at gen
  obtain ⟨ns,_,tail⟩ := Option.bind_eq_some_iff.mp gen
  obtain ⟨out,ok,eq⟩ := Option.bind_eq_some_iff.mp tail
  change some out.1 = some f at eq
  cases Option.some.inj eq
  simp only [generate,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨fo,hp,_,_,rfl⟩ := ok
  have run := WhirHonestPrefix.trace w _ _ hp
  unfold WhirHonestProver.throughEta at run
  exact WhirHonestCompleteBody.masked _ _ _ _ _ _ _ _ _ _ _ _ (f := fo.1) (o := fo.2) run

theorem verified (early : WhirHonestParent.Early l)
    (ready : WhirHonestCompleteMine.Ready A l c h a b d w)
    (f : Wire c.k) (gen : proof c ref l h a b d v w = some f) :
    Answer w (profile c) c.fuel P f (stages c.l c.z (packets c.reg)) := by
  let _ := c.nz
  obtain ⟨valid,lookup,clean⟩ := ready
  unfold proof at gen
  obtain ⟨ns,_,tail⟩ := Option.bind_eq_some_iff.mp gen
  obtain ⟨⟨wire,out,tr⟩,run,eq⟩ := Option.bind_eq_some_iff.mp tail
  change some wire = some f at eq
  have same := Option.some.inj eq
  subst f
  have commit := WhirHonestParent.committed A l w c h.start a b d early clean
  have done := WhirHonestProver.accepted A w c P a b d S v ns commit valid lookup wire out tr run
  obtain ⟨g,o,t,other,yes,le⟩ := response c P a b d w ref S v ns
    ⟨wire,out,tr,run,done⟩ (rows c) ⟨rfl,rfl,rfl,rfl⟩
  cases Option.some.inj (run.symm.trans other)
  exact ⟨_,yes,le⟩

theorem returns (hit : Produced A l c h a b d v w) :
    proof c ref l h a b d v w ≠ none := by
  obtain ⟨ns,found,_,f,o,tr,gen,_⟩ := hit
  refine Option.ne_none_iff_exists'.mpr ⟨f,?_⟩
  unfold proof
  rw [found]
  simp only [Option.bind_eq_bind,Option.bind_some]
  exact Option.bind_eq_some_iff.mpr ⟨(f,o,tr),gen,rfl⟩
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskMint
