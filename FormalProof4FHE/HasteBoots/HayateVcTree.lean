module
public import FormalProof4FHE.HasteBoots.HayateHonest
public import FormalProof4FHE.HasteBoots.HayateVcPrice

@[expose] public section
/-!
# The addressed vector commitment with 512-bit digests

Both the perfect-completeness and multi-extractability statements
refer to the same scheme. Its check replays the expanded paths. A
successful native compact multiproof supplies such a certificate.
-/
namespace FormalProof4FHE.HasteBoots.HayateVcTree

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open HayateDomain (Placement Domain canonical)
open HayatePathCheck (Format)
open HayateLeaves (Codec Tree Reply)
open HayateExpansion (format)
open HayateConditions (len cells)
open HayateHonest (commit)
open HayateVcErrors (errors)
open HayateDatabase (cache)
open OracleComp OracleSpec Quantum Convexity
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 24000
set_option exponentiation.threshold 1024
universe v w

variable {X P C S : Type} {enc : X ↪ Input} {l k b : ℕ}

def Secure (X P C : Type) [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    [Fintype C] [DecidableEq C] (l k : ℕ)
    (sc : DetVectorCommitment X Digest P C (HayatePathCheck.Proof X l k)
      (HayatePathCheck.Proof X l k) l) :=
  IsMultiExtractable.{v,w} (ℓ := len l) (Td := cells X l k) (Pf := cells X l k)
    (fun _ => sc.toVectorCommitment) (fun _ _ => none)
    (StdSimplex.barycenter : StdSimplex ℝ (Fin 1 → X → Digest))
    (fun H => (romVCOracle 1 X Digest H).mixedRuntime) (errors l k)

theorem secure [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    [Fintype C] [DecidableEq C] (key : X ↪ Input)
    (a : Format X P S C l) (c : Format.Commit X P C l k) :
    Secure.{v,w} X P C l k (a.scheme c) := by
  let code := TpDCode.ofFintype (k := 1) (Dm := DmOf (len l) P (cells X l k))
  exact ⟨_,_,_,_,_,_,_,HayateVcSecurity.security.{v,w} key a c code⟩

variable {e : Codec P} (p : Placement e b enc)

theorem compact (D : Database X Digest) (a : Tree) (z : Reply P) (indices : List ℕ)
    (ok : a.checked e b (cache enc D) indices z) :
    ∃ pf, ((format enc e b).checker (commit p)).checkOn D a.root
      (HayateCompact.answers b indices z.values) pf = true :=
  HayateCompact.checker e enc D ok (commit p)

theorem native [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] :
    (HayateHonest.scheme p).toVectorCommitment.PerfectlyCompleteForAll ∧
    Secure.{v,w} X P Digest (2^b) (b+1) (HayateHonest.scheme p) :=
  ⟨HayateHonest.all p,secure enc _ _⟩

theorem concrete [Fintype P] [DecidableEq P] (e : Codec P) (b : ℕ) :
    let vc := HayateHonest.scheme (canonical e b)
    vc.toVectorCommitment.PerfectlyCompleteForAll ∧
      Secure.{v,w} (Domain e b) P Digest (2^b) (b+1) vc :=
  native (canonical e b)

theorem charges {M A : Type} {n : ℕ} {bs : List Bool}
    {g : HayateInteraction.Game M A n bs} (h : HayateCompiler.Estimate g) (hb : b ≤ 21) :
    HayateVcPrice.Estimate g (2^b) (b+1) := by
  refine HayateVcPrice.estimate h ?_ (by omega)
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    (show b+1 ≤ 22 by omega)).trans (by decide +kernel)

end
end FormalProof4FHE.HasteBoots.HayateVcTree
