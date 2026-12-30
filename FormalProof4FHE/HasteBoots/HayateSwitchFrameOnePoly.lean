module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameReduce

@[expose] public section
/-! One iteration of the sumcheck. Keep the exact frames, including
the two polynomial coefficients in their transmitted order. The update
and the growing row point use exactly the same oracle response. -/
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
variable {c : Config a} {b : Args (Atom a)} {i : ℕ} {h t : Cursor}
variable {pos : ℕ} {pts : Slot a} {r : Residual Goldilocks (P a j)}
    {sum : K} {g : List K} {poly : Sextic × Sextic} {ps : List (Sextic × Sextic)}

def evalNext (v : K) (p : Sextic × Sextic) (z : K) :=
  let c := value p.1
  let quad := value p.2
  c + z * ((v - c - c - quad) + z * quad)

def polyCursor (c : Config a) (h : Cursor) (p : Sextic × Sextic) :=
  h.feed c.api.hash [fieldFrame 10 [value p.1,value p.2]]

theorem one_poly (lt : pos < (b.polys i).len)
    (entry : (b.polys i).get pos = .vector 2 (pair poly))
    (ok : Active (engine c) b 188 ((working pts r sum).each b i pos (vector g)) h t) :
    ∃ z s, (∀ w, sample c.api.hash c.feed (polyCursor c h poly) [request 11 1] c.coin.read w =
        w z s) ∧
      Active (engine c) b 188
        ((working pts r (evalNext sum poly z)).each b i (pos+1) (vector (g ++ [z]))) s t := by
  have cur := take_poly ok lt
  rw [entry] at cur
  obtain ⟨out,tp,u,call,more⟩ := poly_fields cur
  obtain ⟨rfl,rfl,hu⟩ := absorb_fields call
  rw [elements_pair] at hu
  subst u
  obtain ⟨ar,tp,s,call,more⟩ := poly_draw more
  change scalarDraw c (polyCursor c h poly) = some (ar,tp,s) at call
  unfold scalarDraw at call
  obtain ⟨z,rfl,rfl,draw⟩ := offer_eq c call
  obtain ⟨v,w,call,more⟩ := poly_next (draw := (vector (a := a) [z]).get)
    (z := .scalar z) more rfl
  change (advance sum (elements (.vector 2 (pair (a := a) poly))) z).map
    (fun e => (scalar e,s)) = some (v,w) at call
  rw [elements_pair,advance,Option.map_some] at call
  cases call
  refine ⟨z,s,draw,?_⟩
  rw [vector,← ofList_snoc]
  exact more

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
