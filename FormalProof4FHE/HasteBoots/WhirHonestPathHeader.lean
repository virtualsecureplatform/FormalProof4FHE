module
public import FormalProof4FHE.HasteBoots.WhirHonestPackagePrelude

@[expose] public section
/-! The path supplies the prior frames and size fields. The remaining
parent equality is precisely agreement of the four commitment roots. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPathHeader
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup Prelude)
open WhirHonestPreludePair (Path par)
open WhirHonestHeader (Header)
open WhirHonestLayout (Layout standalone)
open WhirHonestRound (commitments)
open WhirOodBinding (Auxiliary)
open WhirOtp (Memory)
open WhirLogSelection (Case)
open WhirHonestParent (descriptors before describe)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g)
    (l : Layout) (w : World) (c : Case) (a b d : Memory)

def roots := (commitments w c.ctx (descriptors aux l w c a b d)).roots

def earlyRoots := (commitments w c.ctx (describe aux l w c (before a b d))).roots

theorem early (h : WhirHonestParent.Early l) :
    roots aux l w c a b d 0 = earlyRoots aux l w c a b d 0 := by
  simp only [roots,earlyRoots,commitments,WhirHonestParent.first aux l w c a b d h]

theorem standalone_root (i : Fin 4) (hi : i ≠ 3) :
    roots aux standalone w c a b d i = earlyRoots aux standalone w c a b d i := by
  let cur := WhirHonestParent.input aux standalone w c a b d
  have eq : cur i = before a b d i := by
    fin_cases i <;> first | rfl | exact (hi rfl).elim
  have same := WhirHonestParent.block_eq aux cur (before a b d) i eq
  have desc : descriptors aux standalone w c a b d i =
      describe aux standalone w c (before a b d) i := by
    unfold descriptors describe WhirHonestLayout.info WhirHonestLayout.tree WhirHonestLayout.hash
    simp only [standalone]
    unfold cur standalone at same
    simp only [same]
  simp only [roots,earlyRoots,commitments,desc]

variable {s t : Setup} {i k : ℕ} {mode : Prelude s t i k} (path : Path mode w)

def header : Header :=
  ⟨path.last.prior,path.last.valid,path.last.counts.1,path.last.counts.2.1,path.last.counts.2.2⟩

def Matches (v : Fin 4 → Digest) :=
  path.start.aux = v 0 ∧ path.left.mult = v 1 ∧ path.right.mult = v 2 ∧ path.last.gate = v 3

theorem parent_iff :
    par mode w path = WhirHonestHeader.finish aux l w c (header w path) a b d ↔
      Matches w path (roots aux l w c a b d) := by
  constructor
  · intro eq
    have h := congrArg (fun p : WhirAuxFork.Parent => p.fields.2.2.2) eq
    exact ⟨congrArg Prod.fst h,congrArg (fun v => v.2.1) h,
      congrArg (fun v => v.2.2.1) h,congrArg (fun v => v.2.2.2) h⟩
  · rintro ⟨h0,h1,h2,h3⟩
    unfold par WhirLookupRegistration.parent
    rw [h0,h1,h2,h3]
    rfl

theorem single_iff :
    par mode w path = WhirHonestHeader.finish aux standalone w c (header w path) a b d ↔
      path.start.aux = earlyRoots aux standalone w c a b d 0 ∧
      path.left.mult = earlyRoots aux standalone w c a b d 1 ∧
      path.right.mult = earlyRoots aux standalone w c a b d 2 ∧
      path.last.gate = roots aux standalone w c a b d 3 := by
  rw [parent_iff,Matches,standalone_root _ _ _ _ _ _ 0 (by decide),
    standalone_root _ _ _ _ _ _ 1 (by decide),standalone_root _ _ _ _ _ _ 2 (by decide)]

end
end FormalProof4FHE.HasteBoots.WhirHonestPathHeader
