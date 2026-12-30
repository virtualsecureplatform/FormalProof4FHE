module
public import FormalProof4FHE.HasteBoots.HayateSwitchBackDraw
public import FormalProof4FHE.HasteBoots.HayateSwitchBackPoly

@[expose] public section
/-! Run the child sumcheck backwards from a successful vector result.
The induction determines all array offsets, the exact value threaded
by next, and the accumulated vector passed to the fold. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Model
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open Back (Ensures)
variable {c : Config a} {b : Args (Atom a)} {i : ℕ} {h t : Cursor}
variable {pos : ℕ} {pts : Slot a} {r : Residual Goldilocks (P a j)}
    {sum : K} {g : List K} {poly : Sextic × Sextic} {ps : List (Sextic × Sextic)}

theorem through_next (lt : pos < (b.polys i).len)
    (entry : (b.polys i).get pos = .vector 2 (pair poly))
    {w : K → Cursor → Outcome}
    (ok : sample c.api.hash c.feed (polyCursor c h poly) [Wire.request 11 1] c.coin.read w =
        .done t)
    (cont : ∀ z s, w z s = .done t → Ensures (engine c) b 188
      ((working pts r (evalNext sum poly z)).each b i (pos+1) (vector (g ++ [z]))) s t) :
    Ensures (engine c) b 188 ((working pts r sum).each b i pos (vector g)) h t := by
  obtain ⟨z,s,draw,done⟩ := successful c ok
  apply Back.take_poly lt
  rw [entry]
  refine Back.poly_fields (x := .empty) (y := tape) (u := polyCursor c h poly) ?_ ?_
  · change some (Cell.empty,tape,h.feed c.api.hash [fieldFrame 10
      (elements (.vector 2 (pair (a := a) poly)))]) = _
    rw [elements_pair]
    rfl
  refine Back.poly_draw (x := (vector [z]).cell) (y := tape) (u := s)
    (draw (fun z => (vector [z]).cell)) ?_
  refine Back.poly_next (draw := (vector (a := a) [z]).get) (z := .scalar z)
    (x := scalar (evalNext sum poly z)) (u := s) rfl ?_ ?_
  · change (advance sum (elements (.vector 2 (pair (a := a) poly))) z).map
      (fun e => (scalar e,s)) = _
    rw [elements_pair]
    rfl
  have run := cont z s done
  rw [vector,← ofList_snoc] at run
  exact run

theorem through_steps (len : ps.length = d) (remaining : (b.polys i).len = pos+d)
    (entry : ∀ n p, ps[n]? = some p → (b.polys i).get (pos+n) = .vector 2 (pair p))
    {w : (Fin d → K) → K → Cursor → Outcome}
    (ok : Rust.steps c.api c.feed c.coin d ps h sum w = .done t)
    (cont : ∀ γ v s, w γ v s = .done t → Ensures (engine c) b 193
      ((working pts r v).acc b i (vector (g ++ List.ofFn γ))) s t) :
    Ensures (engine c) b 188 ((working pts r sum).each b i pos (vector g)) h t := by
  induction d generalizing pos ps sum g h with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero len
    subst ps
    have same : pos = (b.polys i).len := by omega
    rw [same]
    have stop := cont Fin.elim0 sum h ok
    rw [List.ofFn_zero,List.append_nil] at stop
    exact Back.end_polys stop
  | succ d ih =>
    cases ps with
    | nil => simp at len
    | cons p ps =>
      rw [List.length_cons,Nat.succ.injEq] at len
      rw [Rust.steps] at ok
      refine through_next (poly := p) (by omega) (entry 0 p rfl) ok ?_
      intro z s done
      have rest (n : ℕ) (q : Sextic × Sextic) (eq : ps[n]? = some q) :
          (b.polys i).get (pos+1+n) = .vector 2 (pair q) := by
        rw [show pos+1+n = pos+(n+1) by omega]
        exact entry (n+1) q eq
      refine ih len (by omega) rest done ?_
      intro γ v u returned
      have tail := cont (Fin.cons z γ) v u returned
      rw [List.ofFn_cons] at tail
      rwa [List.append_assoc,List.singleton_append]

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
