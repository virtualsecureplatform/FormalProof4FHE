module
public import FormalProof4FHE.HasteBoots.WhirHonestBaseCircuit
public import FormalProof4FHE.HasteBoots.WhirHonestBranches

@[expose] public section
/-! At the plain stage the generated masked lanes determine the lower
folds of every physical row, even for repeated references. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPhysical
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirStageWire (Shape Part rows crosses stage record place registered aligned)
open WhirStageRows (forms sent)
open WhirHonestTransforms (Mode)
open WhirHonestLanes (Filled cell folded)
open WhirJointSource (up Values physical)
open WhirJointWeights (actual)
open WhirPulled (lift clear)
open WhirHonestPayload (Source Consistent values cross)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirStageReader (Spec Branch)
open WhirLiftSource (Rep original entry)
open WhirHonestEntries (physicalTables)
noncomputable section

variable {p r : ℕ} {sh : Shape} {u : Fin sh.stages.val} (a : Memory)

theorem direct (v : Values r) (part : Part sh p r u) (mode : Mode)
    (plain : mode.reader = id) (gamma : K) (data : (rows sh).Val)
    (missing : (crosses sh).Val) (i : Fin r)
    (ok : Filled (v i) a part mode gamma data missing i)
    (w : _) (hit : (stage part data).rows i = some w) :
    actual 18 (forms (stage part data)) (up v i) = sent (stage part data) a i := by
  cases e : part.route i with
  | inr ref => simp [stage,e] at hit
  | inl ref =>
    simp only [Filled,e,Sum.elim_inl] at ok
    funext j
    let loc := (WhirStageRows.index (stage part data)).symm j
    obtain ⟨upper,eq⟩ := ok loc.1 loc.2
    simp only [cell,WhirClaimWords.value] at eq
    have adj := WhirHonestTransforms.correct mode (v i) (forms (stage part data) j)
    rw [plain,id_eq] at adj
    refine adj.trans ?_
    unfold forms
    rw [WhirJointWeights.at_lane]
    have row : (stage part data).rows i = some (record data ref) := by simp [stage,e]
    simp only [sent,row,WhirStageRows.Record.read]
    rw [eq]
    change _ = lift (_ + _ - a (ref.off loc.1 + ref.row * (4+p) + loc.2.val))
    rw [add_sub_cancel_right]
    rfl

variable {s : Setup} {n m : ℕ} {c : Chain s n m} {d : Data s} {cfg : Spec d.shape.extra r}
    (b : Branch c d cfg) (src : Source cfg.book) (gamma : K)

def pos := place (cfg.book.parts cfg.j) b.reg b.payload.values

def physicalRows (v : Values r) := physical c d (WhirStageReader.lift b) (pos b) v

theorem lower (ok : Consistent cfg.book src a gamma)
    (written : b.payload.values = values cfg.book src a)
    (i : Rep d) (j : Fin ((WhirStageReader.lift b).count i)) :
    WhirLiftPhysical.folded c d (WhirStageReader.lift b) (physicalRows b src.v) i j =
      clear (entry ((WhirStageReader.lift b).rows i) j) a := by
  let part := cfg.book.parts cfg.j
  have reg := registered part (pos b) b.payload.values (aligned part b.reg b.payload.values)
  funext k
  apply WhirStageRows.registered_lane _ _ reg a src.v _ i j k
  intro t w hit
  have fill := WhirHonestPayload.filled cfg.book src a gamma ok cfg.j t
  rw [← written] at fill
  exact direct a src.v part (src.mode cfg.j) ((src.layout cfg.j).symm.trans cfg.plain)
    gamma b.payload.values _ t fill w hit

open WhirUsedSources (source Id)
open WhirLiftSource (Tables)

def bank (v : Values r) (i : Id d.bank) (k : WhirPulled.Lane d.shape.extra) :=
  (original c d).fold (physicalTables b v (d.bank.root i)) k +
    a ((source d.bank i).off+k.val)

theorem opened (v : Values r) (h : d.bank.masked = bank a b v) (i : Id d.bank) :
    clear (source d.bank i) a = (original c d).fold (physicalTables b v (d.bank.root i)) := by
  funext k
  change d.bank.masked i k - a ((source d.bank i).off+k.val) = _
  rw [h,bank,add_sub_cancel_right]

theorem foldedRows (ok : Consistent cfg.book src a gamma)
    (written : b.payload.values = values cfg.book src a)
    (h : d.bank.masked = bank a b src.v) :
    WhirHonestTerminalRows.Folded a c d (WhirStageReader.lift b) := by
  intro i
  let z := WhirStageReader.lift b
  have eq := WhirLiftPhysical.rows c d z (physicalRows b src.v) i
  have low : WhirLiftPhysical.folded c d z (physicalRows b src.v) i =
      fun j => clear (entry (z.rows i) j) a := funext (lower a b src gamma ok written i)
  rw [low] at eq
  rw [opened a b src.v h,PackedSumcheckSubclaim.Query.fold_eq_list,WhirLiftSource.cut z.depth]
  exact congrArg (MatrixFold.foldAll ((original c d).toList.drop z.depth)) eq

open WhirGkrTerminal (point)
open WhirGkrTree (leaf)
open WhirGkrRewind (Exact mix mix_eval)

theorem sources (v : Values r) (h : d.bank.masked = bank a b v) :
    WhirUsedSources.Valid d.bank (WhirGkrTerminal.q c d) a := by
  constructor
  · intro i
    rw [opened a b v h]
    unfold original WhirGkrTerminal.q
    rw [← ExtensionQuery.Broadcast.evaluate,WhirPulled.query,ExtensionQuery.scalar_evaluate_tensor]
    exact PaddedExtension.encode_padded _ _
  · intro i
    rw [opened a b v h,opened a b v h,WhirUsedSources.same_root]

def Last (v : Values r) :=
  Exact c a s.layers le_rfl (leaf c d (physicalTables b v))

theorem terminal (v : Values r) (h : d.bank.masked = bank a b v) (last : Last a b v) :
    WhirGkrTerminal.Valid c d a := by
  let t := physicalTables b v
  have atLast (i : WhirTopFraction.Row s) (l : Fin 2) :
      WhirGkrTerminal.sum c i a l = ExtensionQuery.evaluate _ (point c) (leaf c d t i l) := by
    change mix (point c 0) (fun j => WhirAuxBuilder.unmask a (WhirGkrTerminal.last c i j)) l = _
    rw [WhirGkrTerminal.last,last i]
    exact mix_eval _ _ _ _
  refine ⟨sources a b v h,fun i => atLast i 0,?_⟩
  intro i
  have auth : WhirGkrTerminal.values c d a = WhirGkrTerminal.trueValues c d t := by
    funext j
    exact WhirPulled.opening _ _ _ _ _ (opened a b v h j)
  rw [atLast,WhirGkrTree.den,auth]

end
end FormalProof4FHE.HasteBoots.WhirHonestPhysical
