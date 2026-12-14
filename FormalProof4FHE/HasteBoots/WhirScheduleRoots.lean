module
public import FormalProof4FHE.HasteBoots.WhirReaderRoots

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirScheduleRoots
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMultiProof (Cache extWord)
open WhirRootReader (digest)
open WhirScalarRoots (Reads word transform)
open WhirMainProbe (cfg)
open WhirMainInner (Readers schedule)
open WhirStageReader (Spec)
open WhirMainConfigured (loc0 loc1 loc2 loc3)
open WhirReaderRoots
open WhirMainCache (withWord)
noncomputable section

variable {S R : Type} {g p r q : ℕ} (step : S → OracleMachine.Command S R)
    (ctx pr : Digest) (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r)

def one (old : Cache) (xs : Input) :=
  (schedule pr grind base).second.src (extWord ctx 1 old (digest xs) 15 4)

def two (old : Cache) (xs : Input) :=
  (WhirMainChecks.third pr grind base).src (extWord ctx 2 old (digest xs) 13 4)

def three (old : Cache) (xs : Input) :=
  (schedule pr grind base).last.src (extWord ctx 3 old (digest xs) 12 3)

theorem readOne (xs : Input) : Reads 1 (fun c => one ctx pr grind base c xs) :=
  transform (word ctx 1 (digest xs) (b := 15) (k := 4) (by decide) (by decide))
    (schedule pr grind base).second.src

theorem readTwo (xs : Input) : Reads 1 (fun c => two ctx pr grind base c xs) :=
  transform (word ctx 2 (digest xs) (b := 13) (k := 4) (by decide) (by decide))
    (WhirMainChecks.third pr grind base).src

theorem readThree (xs : Input) : Reads 1 (fun c => three ctx pr grind base c xs) :=
  transform (word ctx 3 (digest xs) (b := 12) (k := 3) (by decide) (by decide))
    (schedule pr grind base).last.src

theorem firstChecks :
    Alpha pr (fun c => (cfg step ctx pr grind base spec c).first) 0 ∧
    Gamma pr (fun c => (cfg step ctx pr grind base spec c).first) 1 :=
  ⟨alpha step (schedule pr grind base).first 0 (loc0 pr spec)
    (fun _ => WhirMainInitial.block pr spec) (one ctx pr grind base) (initial (WhirMainInitial.block pr spec)),
   gamma step (schedule pr grind base).first 0 (loc0 pr spec)
    (fun _ => WhirMainInitial.block pr spec) (one ctx pr grind base) (initial (WhirMainInitial.block pr spec))
     (readOne ctx pr grind base)⟩

def secondData (old : Cache) :=
  let prev := carry step (schedule pr grind base).first 0 (loc0 pr spec)
    (fun _ => WhirMainInitial.block pr spec) (one ctx pr grind base) (WhirMainCarry.firstEnd pr spec) 15 4
  withWord ctx pr (loc0 pr spec) 17 1 0 (fun _ => old) (prev old)

theorem secondAccess : Access 2 (secondData step ctx pr grind base spec) :=
  attachWord ctx pr (loc0 pr spec) 17 1 0 _ (by decide) (by decide)
    (carry_access step (schedule pr grind base).first 0 (loc0 pr spec)
    (fun _ => WhirMainInitial.block pr spec) (one ctx pr grind base) (WhirMainCarry.firstEnd pr spec) 15 4 (initial (WhirMainInitial.block pr spec))
      (readOne ctx pr grind base))

theorem secondChecks :
    Alpha pr (fun c => (cfg step ctx pr grind base spec c).second) 2 ∧
    Gamma pr (fun c => (cfg step ctx pr grind base spec c).second) 3 :=
  ⟨alpha step (schedule pr grind base).second 1 (loc1 pr spec)
    (secondData step ctx pr grind base spec) (two ctx pr grind base) (secondAccess step ctx pr grind base spec),
   gamma step (schedule pr grind base).second 1 (loc1 pr spec)
    (secondData step ctx pr grind base spec) (two ctx pr grind base) (secondAccess step ctx pr grind base spec)
     (readTwo ctx pr grind base)⟩

def thirdData (old : Cache) :=
  let prev := carry step (schedule pr grind base).second 1 (loc1 pr spec)
    (secondData step ctx pr grind base spec) (two ctx pr grind base) (loc2 pr spec) 13 4
  withWord ctx pr (loc1 pr spec) 13 4 1 (fun _ => old) (prev old)

theorem thirdAccess : Access 4 (thirdData step ctx pr grind base spec) :=
  attachWord ctx pr (loc1 pr spec) 13 4 1 _ (by decide) (by decide)
    (carry_access step (schedule pr grind base).second 1 (loc1 pr spec)
    (secondData step ctx pr grind base spec) (two ctx pr grind base) (loc2 pr spec) 13 4 (secondAccess step ctx pr grind base spec)
      (readTwo ctx pr grind base))

theorem thirdChecks :
    Alpha pr (fun c => (cfg step ctx pr grind base spec c).third) 4 ∧
    Gamma pr (fun c => (cfg step ctx pr grind base spec c).third) 5 :=
  ⟨alpha step (WhirMainChecks.third pr grind base) 2 (loc2 pr spec)
    (thirdData step ctx pr grind base spec) (three ctx pr grind base) (thirdAccess step ctx pr grind base spec),
   gamma step (WhirMainChecks.third pr grind base) 2 (loc2 pr spec)
    (thirdData step ctx pr grind base spec) (three ctx pr grind base) (thirdAccess step ctx pr grind base spec)
     (readThree ctx pr grind base)⟩

def lastData (old : Cache) :=
  let prev := carry step (WhirMainChecks.third pr grind base) 2 (loc2 pr spec)
    (thirdData step ctx pr grind base spec) (three ctx pr grind base) (loc3 pr spec) 12 3
  withWord ctx pr (loc2 pr spec) 9 4 2 (fun _ => old) (prev old)

theorem lastAccess : Access 6 (lastData step ctx pr grind base spec) :=
  attachWord ctx pr (loc2 pr spec) 9 4 2 _ (by decide) (by decide)
    (carry_access step (WhirMainChecks.third pr grind base) 2 (loc2 pr spec)
    (thirdData step ctx pr grind base spec) (three ctx pr grind base) (loc3 pr spec) 12 3 (thirdAccess step ctx pr grind base spec)
      (readThree ctx pr grind base))

theorem lastChecks : Final pr (fun c => (cfg step ctx pr grind base spec c).last) 6 :=
  terminal (loc3 pr spec) (schedule pr grind base).last (lastData step ctx pr grind base spec)
    (lastAccess step ctx pr grind base spec)

end
end FormalProof4FHE.HasteBoots.WhirScheduleRoots
