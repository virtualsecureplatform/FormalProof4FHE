module
public import FormalProof4FHE.HasteBoots.WhirHonestDeep
public import FormalProof4FHE.HasteBoots.WhirHonestTransforms

@[expose] public section
/-! Generate raw Goldilocks lanes from the forward row and encode
the missing cross evaluations after the gamma challenge. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLanes
open WhirGoldFour (K)
open NativeFields (Goldilocks)
open WhirOtp (Memory pad)
open WhirStageRows (Query Stage forms index Record queried)
open WhirStageWire (Shape Part Present Missing stage record claim rows crosses)
open WhirHonestTransforms (Mode)
open WhirPulled (lift Lane)
open WhirJointSource (offset)
open WhirJointWeights (compress actual)
open WhirBooleanRows (dot)
open WhirAuxLinear (combine)
open WhirClaimWords (word encode)
noncomputable section

variable {p r h : ℕ} (v : ℕ → Goldilocks)

def folded (q : Query p) (k : Lane p) :=
  MatrixFold.foldAll q.xs (fun u j => v (offset q.fit u j).val) k

def lanes (s : Stage p r h) (e : Fin (h+1)) :=
  let loc := (index s).symm e
  lift (folded v (s.query loc.1) loc.2)

theorem compressed (s : Stage p r h) (m : Mode) (gamma : K) :
    dot 18 (lift ∘ v) (m.reader (compress (forms s) gamma)) =
      combine (lanes (m.apply v) s) gamma := by
  rw [WhirHonestTransforms.correct m v,WhirJointWeights.linear]
  apply congrArg (fun f => combine f gamma)
  funext e
  exact WhirJointWeights.at_lane _ _ _ _

variable {sh : Shape} {i : Fin sh.stages.val} (a : Memory)
    (part : Part sh p r i) (m : Mode) (gamma : K)
    (data : (rows sh).Val) (cross : (crosses sh).Val)

def cell (ref : Present sh p i) (q : Fin (sh.queries i).val) (k : Lane p) (upper : Bool) :=
  word (folded (m.apply v) (part.query q) k +
    a (ref.off q + ref.row * (4+p) + k.val)) upper

def crossWord (ref : Missing sh) (flags : Fin 4 → Bool) :=
  encode (combine (lanes (m.apply v) (stage part data)) gamma + pad a ref.off) flags

def Filled (j : Fin r) :=
  (part.route j).elim (fun ref => ∀ q k, ∃ upper,
    (record data ref q).masked k = WhirMultiProof.baseValue (cell v a part m ref q k upper))
    (fun ref => ∃ flags, cross ref.vector ref.row = crossWord v a part m gamma data ref flags)

theorem present (ref : Present sh p i) (j : Fin r) (e : part.route j = .inl ref)
    (ok : Filled v a part m gamma data cross j) :
    (claim part data cross gamma j).read a =
      combine (lanes (m.apply v) (stage part data)) gamma := by
  simp only [Filled,e,Sum.elim_inl] at ok
  have hit : (stage part data).rows j = some (record data ref) := by simp [stage,e]
  simp only [claim,e,Sum.elim_inl,WhirStageRows.queried_eq _ a j _ hit]
  apply congrArg (fun f => combine f gamma)
  funext z
  let loc := (index (stage part data)).symm z
  obtain ⟨upper,eq⟩ := ok loc.1 loc.2
  simp only [WhirStageRows.sent,hit,Record.read,lanes]
  simp only [cell,WhirClaimWords.value] at eq
  rw [eq]
  change lift (_ + _ - a (ref.off loc.1 + ref.row * (4+p) + loc.2.val)) = _
  rw [add_sub_cancel_right]
  rfl

theorem routed (j : Fin r) (mode : part.transpose = m.reader)
    (ok : Filled v a part m gamma data cross j) :
    dot 18 (lift ∘ v) (part.transpose (compress (forms (stage part data)) gamma)) =
      (claim part data cross gamma j).read a := by
  rw [mode,compressed]
  cases e : part.route j with
  | inl ref => exact (present v a part m gamma data cross ref j e ok).symm
  | inr ref =>
    simp only [Filled,e,Sum.elim_inr] at ok
    obtain ⟨flags,eq⟩ := ok
    simp only [claim,e,Sum.elim_inr,WhirStageWire.missing,WhirStageRows.cross_eq,
      eq,crossWord,WhirClaimWords.decoded,add_sub_cancel_right]

end
end FormalProof4FHE.HasteBoots.WhirHonestLanes
