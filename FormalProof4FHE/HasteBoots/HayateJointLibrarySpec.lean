module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryService

@[expose] public section
/-! A compositional equivalence for the observed return,
including its digest and all cursor entries. Missing challenges
prevent every normal successful return. -/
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

open Model (Config bundle scalar)
variable {cfg : Config a} {b : Inputs (Atom a)} {v : View (P a j)}
    {x : Rust.Round} {layer : ℕ} {y : (P a j).Col → K} {ids : (P a j).Draws}
    {o : Outcome} {s r : Site (Atom a) Cursor}


def realizes (cfg : Config a) (s : Site (Atom a) Cursor) (o : Outcome) :=
  ∀ d t, (machine cfg).agrees s (.present (Model.digest d)) t (o = .done t ∧ d = t.state)

theorem leads (step : (machine cfg).leads s r) (more : realizes cfg r o) :
    realizes cfg s o := fun d t => step.agree (more d t)

theorem reject (no : (machine cfg).rejects s) (bad : ∀ t, o ≠ .done t) :
    realizes cfg s o := by
  intro d t
  exact (no _ t).change (by simp [bad t])

theorem denied (no : (machine cfg).rejects s) : realizes cfg s .reject :=
  reject no (by intro t h; cases h)

theorem sampled {Y Z : Type} {op : Option Z} {dst : Z → Site (Atom a) Cursor}
    {frames : List Frame} {read : Response → Option Y} {pack : Y → Cursor → Z}
    {k : Y → Cursor → Outcome}
    (step : (machine cfg).sends s op dst)
    (eq : op = (cfg.feed.get read (h.feed cfg.api.hash frames).state).map
      (fun z => pack z (h.feed cfg.api.hash frames).ask))
    (more : ∀ z t, realizes cfg (dst (pack z t)) (k z t)) :
    realizes cfg s (sample cfg.api.hash cfg.feed h frames read k) := by
  simp only [sample]
  cases get : cfg.feed.get read (h.feed cfg.api.hash frames).state with
  | none =>
    rw [get,Option.map_none] at eq
    exact reject (step.stop eq) (by intro t h; cases h)
  | some z =>
    rw [get,Option.map_some] at eq
    exact leads (step.pass eq) (more z _)

theorem wrap_eq (act : Model.Write a) :
    wrap (tape h) h act = act.map (fun p => (p.1,tape p.2.2,p.2.2)) := by
  simp only [wrap,tape,Cell.field,↓reduceIte,Model.digest]

def written (x : Slot a) (s : Cursor) := (x,tape (a := a) s,s)

theorem field (tag : ℕ) (x : Slot a) (s : Cursor) :
    (service cfg).modify 169 (tape s) [.word tag,x] s =
      some (written .empty (s.feed cfg.api.hash
        [fieldFrame (Fin.ofNat 256 tag) (elements x)])) := by
  change wrap (tape s) s (Model.write cfg 21 Model.tape [.word tag,x] s) = _
  rw [wrap_eq]
  rfl

theorem bind (d : Digest) (s : Cursor) :
    (service cfg).modify 179 (tape s) [.word 8,Model.digest d] s =
      some (written .empty (s.feed cfg.api.hash [⟨8,List.ofFn d⟩])) := by
  change wrap (tape s) s (Model.write cfg 30 Model.tape [.word 8,Model.digest d] s) = _
  rw [wrap_eq]
  rfl

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
