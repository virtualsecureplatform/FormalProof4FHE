module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMessages
public import FormalProof4FHE.HasteBoots.WhirHonestGkrFrames

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionOutput
open WhirGoldFour (K)
open WhirGateSteps (Msg)
open WhirLookupRegistration (Setup)
open WhirOtp (Memory pad)
open WhirGkrLayout (Chain Index)
open WhirGkrRewind (node tree halves)
open WhirGkrTree (Nonzero)
open WhirHonestPointers (Plan)
open WhirTopFraction (Row start cells rational)
open WhirHonestChainWriter (leaves canonical initial header product)
open WhirNativeFractionTree (Copies siblings atRow)
open WhirClaimWords (decoded encode)
open WhirAuxBuilder (unmask)
noncomputable section

variable {s : Setup} {n m r : ℕ} (c : Chain s n m) (a : Memory) (p : Plan s r) (i : Row s)

def top : Msg := halves (tree (leaves c p) 0 (Nat.zero_le _)) i Fin.elim0
def finalRow (pos : 0 < s.layers) : Msg := atRow (tree (leaves c p) 1 pos) i 0

theorem restore (pos : 0 < s.layers) (copies : Copies (leaves c p)) :
    top c p i = siblings (node (finalRow c p i pos)) (node (finalRow c p i pos)) := by
  unfold top finalRow
  rw [WhirGkrRewind.branch (s := s) ⟨0,pos⟩]
  exact WhirNativeFractionTree.root _ (WhirNativeFractionTree.copiesTree _ copies _ pos) _

theorem nonzero (nz : Nonzero (leaves c p) i) : node (top c p i) 1 ≠ 0 := by
  have h := WhirHonestFractionWords.rootNonzero _ i nz
  exact mul_ne_zero (h (false,())) (h (true,()))

theorem denominator :
    product c a p (canonical s) i = node (top c p i) 1 := by
  simp only [product,cells,initial,WhirTopFraction.slot,WhirHonestPointers.top,
    unmask,decoded]
  repeat' erw [add_sub_cancel_right]
  rfl

theorem quotient (nz : Nonzero (leaves c p) i) :
    rational (cells s (initial c a p (canonical s)) i) a =
      node (top c p i) 0 * (node (top c p i) 1)⁻¹ := by
  let t := top c p i
  have h : t 2 * t 3 ≠ 0 := nonzero c p i nz
  have nz2 := left_ne_zero_of_mul h
  have nz3 := right_ne_zero_of_mul h
  simp only [rational,cells,initial,WhirTopFraction.slot,WhirHonestPointers.top,
    unmask,decoded]
  repeat' erw [add_sub_cancel_right]
  change t 0 / t 2 + t 1 / t 3 = (t 0*t 3 + t 1*t 2)*(t 2*t 3)⁻¹
  field_simp

theorem headerWords (nz : Nonzero (leaves c p) i) :
    let d := header c a p (canonical s)
    let t := top c p i
    let o := start s + 28*i.val
    d.evals i = WhirHonestBatch.pack (fun j => t j + pad a (o+4*j.val)) ∧
    d.sums i = encode (node t 0 * (node t 1)⁻¹ + pad a (o+16)) (fun _ => false) ∧
    d.dens i = encode (node t 1 + pad a (o+20)) (fun _ => false) ∧
    d.invs i = encode ((node t 1)⁻¹ + pad a (o+24)) (fun _ => false) := by
  simp only [header,quotient c a p i nz,denominator]
  exact ⟨rfl,rfl,rfl,rfl⟩

include c in
theorem headerFits : start s + 28*i.val + 28 ≤ WhirStageWeights.usable := by
  have h := c.capacity
  unfold WhirTopFraction.masks at h
  have lt : i.val < WhirLookupLayout.slots s.keys := i.isLt
  omega

include c in
theorem childFits (j : Index s) :
    WhirGkrLayout.base j i + 16 ≤ WhirStageWeights.usable := by
  have h := c.capacity
  have lt := WhirGkrLayout.bound j i
  unfold WhirGkrLayout.base
  omega

theorem child (j : Index s) :
    (WhirHonestGkrFrames.wires c a p (canonical s) j).children i =
      WhirHonestBatch.pack (fun u =>
        halves (tree (leaves c p) (j.val+1) j.isLt) i (c.layers j).rho u +
          pad a (WhirGkrLayout.base j i + 4*u.val)) := rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionOutput
