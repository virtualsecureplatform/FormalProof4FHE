module
public import FormalProof4FHE.HasteBoots.HayateAuthenticated
public import FormalProof4FHE.HasteBoots.HayateRustAccess

@[expose] public section
/-!
# From the native WHIR transcript to the authenticated verifier

These statements consume the exact pages assigned to a single opening.
They impose no condition on the contents of other packets in the proof.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustProof

open HayateProfiles (Tape)
open HayateCandidates (Row)
open HayateQuantumFold (scalar)
open HayateGoldSix (K)
open HayateEta (beta)
open HayateOpeningScript (Replies data)
open HayateAuthenticated (Main Key)
open HayateRustAccess (read_raw rest)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

variable {prof : Protocol16BlowupProfile} {r g : Nat} {w : Row}
    {cache : Cache} {l : List Tape}

theorem plain (v : Key prof g) (small : g ≤ 1024)
    {values : Fin (26*g+13) → K} {eta : Tape}
    (ok : (v.auth (scalar eta)).verify cache (HayateKey.combined w values (scalar eta)) l) :
    (v.opening small w values).verify cache (eta :: l) := by
  simp only [HayateAuthenticated.Key.opening,HayateVerification.Check.bind,
    HayateVerification.Check.opening,HayateDraws.wide,List.headD_cons]
  exact ok

theorem coins (z : Fin r → Tape) (x y : Tape) (l : List Tape) :
    HayateDraws.coins r (List.ofFn z ++ x :: y :: l) = ⟨z,x,y⟩ := by
  simp only [HayateDraws.coins,read_raw,rest,List.headD_cons,List.tail_cons]

theorem after_rows (z : Fin r → Tape) (x y : Tape) (l : List Tape) :
    (List.ofFn z ++ x :: y :: l).drop (HayateRowScript.bill r).length = l := by
  simp [HayateRowScript.bill,← List.drop_drop]

theorem lifted (m : Main prof r) {values : Fin r → K} {z z' x y : Tape}
    {rows : Fin r → Tape}
    (ok : (m.auth (scalar ∘ rows)).verify cache
      ((data w values m.replies z z').combined 18 (scalar ∘ rows) (scalar x) (scalar y)) l) :
    (m.opening w values).verify cache (z :: z' :: (List.ofFn rows ++ x :: y :: l)) := by
  simp only [HayateAuthenticated.Main.opening,HayateVerification.Check.bind,
    HayateVerification.Check.opening,HayateDraws.point,List.headD_cons,
    List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,HayateDraws.rows,
    coins,after_rows]
  refine (congrArg (fun coeff => (m.auth coeff).verify cache
    ((data w values m.replies z z').combined 18 (scalar ∘ rows) (scalar x) (scalar y)) l)
      ?_).mpr ok
  simp only [HayateDraws.rows,List.drop_succ_cons,List.drop_zero,coins]
/-- The WHIR verifier itself uses one table per switching claim.
The gate count is provided by its caller. -/
structure Switch (prof : Protocol16BlowupProfile) (n : Nat) where
  source : HayateInitial.Source false (11+beta prof) n
  blocks : source.Proof
  y : K
  tail : HayateSuffix.Key

namespace Switch

def auth (v : Switch prof r) (eta : K) :=
  let h := HayateFront.key prof v.y (v.tail.proof prof v.source.layout.ctx)
  let t : Fin r → K := fun i => eta^i.val
  (show HayateMultiproof.Opening
      (h.proof (HayateKey.params prof) (WhirAgreement.mix v.source.rows t)) from
    .next _ _ (v.blocks.linear t) rfl (v.tail.auth prof v.source.layout.ctx))

def Valid (v : Switch prof r) (w : Row) (values : Fin r → K) (cache : Cache) (l : List Tape) :=
  ∃ coin tail, l = coin :: tail ∧
    (v.auth (scalar coin)).verify cache
      ⟨w,WhirAuxLinear.combine values (scalar coin)⟩ tail

def packet (v : Switch prof (26*g+13)) {u : HayateStagePrefix.Size}
    (batch : u.Sparse 11 (26*g+13)) : Key prof g :=
  ⟨v.source,v.blocks,u,batch,v.y,v.tail⟩

theorem Valid.verify {v : Switch prof (26*g+13)} {values : Fin (26*g+13) → K}
    {u : HayateStagePrefix.Size} (h : v.Valid w values cache l) (small : g ≤ 1024)
    (batch : u.Sparse 11 (26*g+13)) :
    ((v.packet batch).opening small w values).verify cache l := by
  obtain ⟨coin,tail,rfl,ok⟩ := h
  exact plain _ small ok

end Switch
end
end FormalProof4FHE.HasteBoots.HayateRustProof
