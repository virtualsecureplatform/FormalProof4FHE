module
public import FormalProof4FHE.HasteBoots.HayateJointLibraryPoly

@[expose] public section
/-! Executing a whole sumcheck vector with the exact
declared length. The empty vector takes the exhausted iterator path. -/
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


def folding (b : Inputs (Atom a)) (i : ℕ) (pts : Slot a) (r : Residual Goldilocks (P a j))
    (sum : K) (g : List K) (s : Cursor) : Site (Atom a) Cursor :=
  ⟨229,JointVM.foldState (pending pts r sum s) b i (Model.vector g),s⟩

theorem all_polys {cont : (Fin d → K) → K → Cursor → Outcome}
    (len : ps.length = d) (remaining : (JointVM.polys b i).len = pos+d)
    (entry : ∀ n p, ps[n]? = some p → (JointVM.polys b i).get (pos+n) = .vector 2 (Model.pair p))
    (more : ∀ γ e s, realizes cfg (folding b i pts res e (g ++ List.ofFn γ) s) (cont γ e s)) :
    realizes cfg (nextPoly b i pos pts res total g h)
      (Rust.steps cfg.api cfg.feed cfg.coin d ps h total cont) := by
  induction d generalizing pos ps total g h with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero len
    subst ps
    rw [Rust.steps]
    refine leads (JointVM.end_polys (service cfg) b h (pending pts res total h) i pos
      (Model.vector g) (by omega)) ?_
    have done := more Fin.elim0 total h
    rw [List.ofFn_zero,List.append_nil] at done
    exact done
  | succ d ih =>
    cases ps with
    | nil => simp at len
    | cons p ps =>
      rw [List.length_cons,Nat.succ.injEq] at len
      have rest (n : ℕ) (q : Sextic × Sextic) (eq : ps[n]? = some q) :
          (JointVM.polys b i).get (pos+1+n) = .vector 2 (Model.pair q) := by
        rw [show pos+1+n = pos+(n+1) by omega]
        exact entry (n+1) q eq
      rw [Rust.steps]
      refine one_poly (poly := p) (by omega) (entry 0 p rfl) ?_
      intro z t
      refine ih (pos := pos+1) len (by omega) rest ?_
      intro γ e s
      have done := more (Fin.cons z γ) e s
      rw [List.ofFn_cons] at done
      rw [List.append_assoc,List.singleton_append]
      exact done

theorem run_polys {cont : (Fin d → K) → K → Cursor → Outcome}
    (step : i < b.size) (here : b.round i = Model.round x) (len : x.polys.val.length = d)
    (more : ∀ γ e s, realizes cfg (folding b i pts res e (List.ofFn γ) s) (cont γ e s)) :
    realizes cfg ⟨211,JointVM.live (pending pts res total h) b i,h⟩
      (Rust.steps cfg.api cfg.feed cfg.coin d x.polys.val h total cont) := by
  have remaining : (JointVM.polys b i).len = 0+d := by
    rw [JointVM.polys,here,Nat.zero_add]
    exact len
  have entry (n : ℕ) (p : Sextic × Sextic) (eq : x.polys.val[n]? = some p) :
      (JointVM.polys b i).get (0+n) = .vector 2 (Model.pair p) := by
    rw [JointVM.polys,here,Nat.zero_add]
    exact ofList_get (fun q => .vector 2 (Model.pair q)) _ eq
  refine leads (JointVM.start_polys (service cfg) b h i (pending pts res total h) step) ?_
  exact all_polys (total := total) (h := h) (pts := pts) (res := res) (g := [])
    len remaining entry more

end Library.Release

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
