module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryTerminal

@[expose] public section
/-! The loop advances the quadratic sum and stores each
challenge in the order in which it was sampled. -/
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

variable {pos : ℕ} {pts : Slot a} {res : Residual Goldilocks (P a j)}
    {total : K} {g : List K} {poly : Sextic × Sextic} {ps : List (Sextic × Sextic)}


def pending (pts : Slot a) (r : Residual Goldilocks (P a j)) (sum : K) (s : Cursor) :
    Pending (Atom a) := ⟨tape s,pts,Model.scalar sum,.custom (.residual j r)⟩

def nextPoly (b : Inputs (Atom a)) (i pos : ℕ) (pts : Slot a)
    (r : Residual Goldilocks (P a j)) (sum : K) (g : List K) (s : Cursor) :
    Site (Atom a) Cursor :=
  ⟨224,JointVM.each (pending pts r sum s) b i pos (Model.vector g),s⟩

theorem wrap_offer {Y : Type} (fr : Frame) (read : Response → Option Y) (pack : Y → Slot a) :
    wrap (tape h) h (Model.offer cfg h fr read pack) =
      (cfg.feed.get read (h.feed cfg.api.hash [fr]).state).map
        (fun y => written (pack y) (h.feed cfg.api.hash [fr]).ask) := by
  rw [wrap_eq,Model.offer,Option.map_map]
  rfl

theorem one_poly {cont : K → Cursor → Outcome} (lt : pos < (JointVM.polys b i).len)
    (entry : (JointVM.polys b i).get pos = .vector 2 (Model.pair poly))
    (more : ∀ z t, realizes cfg
      (nextPoly b i (pos+1) pts res (Model.evalNext total poly z) (g ++ [z]) t) (cont z t)) :
    realizes cfg (nextPoly b i pos pts res total g h)
      (sample cfg.api.hash cfg.feed (Model.polyCursor cfg h poly) [request 11 1] cfg.coin.read cont) := by
  let m := service cfg
  let u := Model.polyCursor cfg h poly
  let p := pending pts res total
  let arr := Model.vector (a := a) g
  let pair := Model.pair (a := a) poly
  have absorbed : m.modify 169 (tape h) [.word 10,.vector 2 pair] h =
      some (written .empty u) := by
    rw [field,Model.elements_pair]
    rfl
  refine leads (JointVM.fetch_poly m b h (p h) i pos arr lt pair entry) ?_
  refine leads ((JointVM.poly_fields m b h (p h) i (pos+1) arr pair).pass absorbed) ?_
  refine sampled (pack := fun z t => written (Model.vector [z]).cell t)
    (JointVM.poly_draw m b u (p u) i (pos+1) arr pair)
    (wrap_offer (cfg := cfg) (h := u) (request 11 1) cfg.coin.read
      (fun z => (Model.vector [z]).cell)) ?_
  intro z t
  refine leads (JointVM.poly_get m b t (p t) i (pos+1) arr pair
    (Model.vector [z]).get (.scalar z) rfl) ?_
  have op : m.read 204 [(p t).value,.vector 2 pair,.custom (.scalar z)] t =
      some (Model.scalar (Model.evalNext total poly z),t) := by
    change (Model.advance total (elements (.vector 2 (Model.pair (a := a) poly))) z).map
      (fun e => (Model.scalar e,t)) = _
    rw [Model.elements_pair]
    rfl
  refine leads ((JointVM.poly_next m b t (p t) i (pos+1) arr pair (.scalar z)).pass op) ?_
  refine leads (JointVM.poly_push m b t (p t) i (pos+1) arr (.scalar z)
    (Model.scalar (Model.evalNext total poly z))) ?_
  have step := more z t
  rw [nextPoly,Model.vector,← ofList_snoc] at step
  exact step

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
