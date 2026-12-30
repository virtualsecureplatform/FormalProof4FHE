module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameOnePoly

@[expose] public section
/-! Induction over the remaining transmitted polynomials, with the
actual child iterator offset and accumulated vector as invariants. No
externally supplied challenge vector or sumcheck trace is needed. -/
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

theorem all_polys (len : ps.length = d) (remaining : (b.polys i).len = pos+d)
    (entry : ∀ n p, ps[n]? = some p → (b.polys i).get (pos+n) = .vector 2 (pair p))
    (ok : Active (engine c) b 188 ((working pts r sum).each b i pos (vector g)) h t) :
    ∃ γ v s, (∀ w, Rust.steps c.api c.feed c.coin d ps h sum w = w γ v s) ∧
      Active (engine c) b 193
        ((working pts r v).acc b i (vector (g ++ List.ofFn γ))) s t := by
  induction d generalizing pos ps sum g h with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero len
    subst ps
    have same : pos = (b.polys i).len := by omega
    subst pos
    refine ⟨Fin.elim0,sum,h,fun w => by rw [Rust.steps],?_⟩
    rw [List.ofFn_zero,List.append_nil]
    exact end_polys ok
  | succ d ih =>
    cases ps with
    | nil => simp at len
    | cons p ps =>
      obtain ⟨z,u,draw,more⟩ := one_poly (poly := p) (by omega) (entry 0 p rfl) ok
      rw [List.length_cons,Nat.succ.injEq] at len
      have rest (n : ℕ) (q : Sextic × Sextic) (eq : ps[n]? = some q) :
          (b.polys i).get (pos+1+n) = .vector 2 (pair q) := by
        rw [show pos+1+n = pos+(n+1) by omega]
        exact entry (n+1) q eq
      obtain ⟨γ,v,s,k,done⟩ := ih len (by omega) rest more
      refine ⟨Fin.cons z γ,v,s,?_,?_⟩
      · intro w
        rw [Rust.steps]
        change sample c.api.hash c.feed (polyCursor c h p) [request 11 1] c.coin.read
          (fun z' u' => Rust.steps c.api c.feed c.coin d ps u' (evalNext sum p z')
            (fun γ => w (Fin.cons z' γ))) = _
        rw [draw,k]
      rw [List.ofFn_cons]
      rwa [List.append_assoc,List.singleton_append] at done

end Model

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
