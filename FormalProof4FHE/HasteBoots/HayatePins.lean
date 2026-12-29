module
public import FormalProof4FHE.HasteBoots.HayateReopen

@[expose] public section
/-!
# Public codewords authenticated by the verifier log

For a pinned row, authenticate the entire containing column group
against its tree root and compare the selected slot with the public
polynomial. The other slots need not be public. The compact opening
fixes the group descriptors. No public claim is made about a row
without a pin.
-/
namespace FormalProof4FHE.HasteBoots.HayatePins

open HayateInitial (Source)
open HayateLeaves (Reply Tree)
open HayateBundles (Code)
open HayateBlocks (Row base)
open HayateCandidates (polynomial)
open HayateAffine (Public pinnedRows)
open HayateBase (up)
open HayateTerminal (source blocks)
open HayateRecheck (verified initial)
open WhirCacheAgreement (Extends)
open WhirMultiProof (Cache Raw Collision baseValue)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

variable {r b d : ℕ} {lift : Bool} {s : Source lift b r} (p : s.Proof)
    (c : Code (2^b) d) (pub : Public r) (old : Cache)

def row (i : Fin r) : Row :=
  s.layout.flatten p.desc p.valid p.values p.paths s.old (i.cast s.size.symm)

/-- The group may be recomputed from public data. The full path
    check uses only entries in the named log. -/
def Confirmed := ∀ i v, pub i = some v →
  let a := row p i
  ∃ z : Reply (Fin a.arity → Raw),
    a.tree.checked (base s.layout.lift s.layout.ctx a.arity) b old (List.range (2^b)) z ∧
    ∀ j, (polynomial d (up ∘ v)).eval (c.xs j) = up (baseValue (z.values j.val a.slot))

variable {old} {final : Cache}

theorem fixed (le : Extends old final) (free : ¬ Collision final)
    {ix : List ℕ} (ok : p.check old ix) :
    s.layout.tags (fun _ => final) = p.desc :=
  s.layout.fixed p.desc p.valid p.values p.paths (fun _ => final) b final ix
    (initial le p ok) (HayateTerminal.base final free s) s.positive

theorem pinned (le : Extends old final) (free : ¬ Collision final)
    {ix : List ℕ} (ok : p.check old ix) (h : Confirmed p c pub old) :
    pinnedRows d pub c (source final s).rows := by
  intro i v yes j
  obtain ⟨z,pass,eq⟩ := h i v yes
  have check := verified le pass final
  have good : ¬ (Tree.mk final (row p i).tree.root).changed b final := by
    rintro (bad|⟨_,_,_,hp,hn⟩)
    · exact free bad
    exact hn hp
  have read := Tree.binding _ _ _ _ _ _ check good j.val (List.mem_range.mpr j.isLt)
  change (polynomial d (up ∘ v)).eval (c.xs j) =
    s.layout.frozen (fun _ => final) b (i.cast s.size.symm) j
  rw [s.layout.origin _ _ p.values p.paths _ _ (fixed p le free ok),eq j]
  exact congrArg (fun a => up (baseValue (a (row p i).slot))) read.symm

end
end FormalProof4FHE.HasteBoots.HayatePins
