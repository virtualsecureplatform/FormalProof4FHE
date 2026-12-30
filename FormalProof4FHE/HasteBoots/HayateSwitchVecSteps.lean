module
public import FormalProof4FHE.HasteBoots.HayateSwitchProjection

@[expose] public section
/-! List-based traversal of Rust sumcheck coefficients and the
second symbol-count guard. The continuation receives fold coordinates
in challenge order. Authentication already enforces the size needed for
the dot products over opened rows. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}

variable {d : ℕ}
    (api : Backend) (f : Feed) (coin : Sampler Response K)


def steps : (d : ℕ) → List (Sextic × Sextic) → Cursor → K →
    ((Fin d → K) → K → Cursor → Outcome) → Outcome
  | 0,[],s,v,k => k Fin.elim0 v s
  | d+1,x::xs,s,v,k =>
    let c := value x.1
    let top := value x.2
    let t := Cursor.feed api.hash s [fieldFrame 10 [c,top]]
    sample api.hash f t [request 11 1] coin.read fun z t' =>
      steps d xs t' (c + z * ((v - c - c - top) + z * top)) fun γ => k (Fin.cons z γ)
  | _,_,_,_,_ => .reject

theorem step_eq {xs : List (Sextic × Sextic)} {ps : Fin d → Poly2 K}
    (eq : List.ofFn ps = xs.map polynomial) (s : Cursor) (v : K)
    (k : (Fin d → K) → K → Cursor → Outcome) :
    steps api f coin d xs s v k = scalars api.hash f coin d s v ps k := by
  induction d generalizing xs s v with
  | zero =>
    cases xs with
    | nil => rfl
    | cons => simp at eq
  | succ d ih =>
    rw [List.ofFn_succ] at eq
    cases xs with
    | nil => simp at eq
    | cons x xs =>
      obtain ⟨h,t⟩ := List.cons.inj eq
      rw [steps,scalars,h]
      simp only [polynomial,advance]
      exact congrArg (sample _ _ _ _ _) (funext fun z => funext fun u => ih t u _ _)

def inspect (fmt : Format p) (root : Digest) (x : Round) (γ : Fin p.d → K)
    (ids : p.Draws) (s : Cursor) (k : (p.Col → K) → Cursor → Outcome) :=
  match fmt.authenticate api x.opening root ids with
  | none => Outcome.reject
  | some keys =>
    if x.symbols.val.length = fmt.width * (Wire.positions ids).length then
      k (fmt.observe x.opening ids γ) (s.record keys)
    else .reject

theorem inspect_eq (fmt : Format p) (root : Digest) (x : Round) (γ : Fin p.d → K)
    (ids : p.Draws) (s : Cursor) (k : (p.Col → K) → Cursor → Outcome) :
    inspect api fmt root x γ ids s k =
      inspectColumns api fmt root x.opening γ ids s k := by
  unfold inspect inspectColumns
  cases hk : fmt.authenticate api x.opening root ids with
  | none => rfl
  | some keys =>
    dsimp only
    simp only [Format.authenticate,Backend.authenticate,Round.opening,List.length_map] at hk
    split at hk
    · rename_i eq
      rw [ite_eq_left eq.symm]
    contradiction

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
