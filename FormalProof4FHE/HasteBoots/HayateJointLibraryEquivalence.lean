module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryRun

@[expose] public section
/-! Whole-method correspondence for the two released
schedules. The equivalence includes the initial locals, returned
digest and every registered cursor entry. The dispatcher defines
the primitive and external call boundary. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
open HayateDesign NativeFields
open HayateGoldSix (K)
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Library.JointVM (Inputs Work)
open Model (P Slot Atom stageAt fields digest round elements vector points pair)
set_option maxRecDepth 36000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Library.Release
variable {a : Setup} {j k : Fin 6} {n i d : ℕ} {w : Fin 1024}
    {c : Vectors.Claim w} {u : Vectors.Authentication}
    {h t : Cursor} {api : Backend} {f : Feed} {rest : SetupTail} {role : Bool}

open Model (Config)
variable {cfg : Config a} {b : Inputs (Atom a)} {v : View (P a j)}
    {x : Rust.Round} {layer : ℕ} {y : (P a j).Col → K} {ids : (P a j).Draws}
    {o : Outcome} {s r : Site (Atom a) Cursor}


theorem key_route : Starts (j := 0) (k := 1) (tail := .last (P a 1))
    (l := rowMajor (P a 0) (P a 1) rfl)
    (Model.config a api f false) (load a false rest api c u)
    (switchSource liveRoots a) (keyFormat liveRoots a) :=
  ⟨rfl,rfl,by change 0 < 1; decide,rfl,rfl,rfl,rfl,.last rfl rfl⟩

theorem main_route : Starts (j := 2) (k := 3) (tail := Verifier.mainTail a)
    (l := rowMajor (P a 2) (P a 3) (by simp only [Model.P,plan]; decide +kernel))
    (Model.config a api f true) (load a true rest api c u)
    (rotateSource liveRoots a) (mainFormat liveRoots a) := by
  refine ⟨rfl,rfl,by change 0 < 3; decide,rfl,rfl,rfl,rfl,?_⟩
  exact .step (j := 3) (k := 4) rfl (by change 1 < 3; decide) rfl
    (link liveRoots a (i := 3) (j := 4) (by decide +kernel) (by decide +kernel))
    (.step (j := 4) (k := 5) rfl (by change 2 < 3; decide) rfl
      (link liveRoots a (i := 4) (j := 5) (by decide +kernel) (by decide +kernel))
      (.last rfl rfl))

theorem verifier (a : Setup) (api : Backend) (f : Feed) (rest : SetupTail) (role : Bool)
    (c : Vectors.Claim w) (u : Vectors.Authentication) :
    realizes (Model.config a api f role) ((load a role rest api c u).entry (initial role rest api c))
      (Vectors.verify api f rest a role c u) := by
  cases role
  · exact verifyAt (key_route (a := a) (api := api) (f := f) (rest := rest) (c := c) (u := u)) Iff.rfl
  exact verifyAt (main_route (a := a) (api := api) (f := f) (rest := rest) (c := c) (u := u)) Iff.rfl

theorem runs_iff (d : Digest) :
    runs a api f rest role c u d t ↔
      Vectors.verify api f rest a role c u = .done t ∧ d = t.state :=
  verifier a api f rest role c u d t (fun _ => .empty)

theorem success :
    (∃ d, runs a api f rest role c u d t) ↔ Vectors.verify api f rest a role c u = .done t := by
  constructor
  · rintro ⟨d,ok⟩
    exact ((runs_iff d).mp ok).1
  exact fun e => ⟨t.state,(runs_iff _).mpr ⟨e,rfl⟩⟩

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
