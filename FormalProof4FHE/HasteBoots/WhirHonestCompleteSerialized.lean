module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteTables

@[expose] public section
/-! Install the compact payload at the selected digest and prove that the parser recovers the generated wire. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteSerialized
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroundQueries (answer)
open WhirHonestCompleteTables (src write decoded)
open WhirHonestCompleteMain (Trace edge wire)
open WhirHonestCompleteSupply (Issued covered)
open WhirHonestCompleteSchedule (mine)
open WhirHonestCompleteColumns (desc)
open WhirHonestCompleteHead (key Source)
open WhirStageReader (Spec Message)
open WhirMainInner (Readers)
open WhirLiftCache (Block)
open WhirTableWire (Layout layout Payload)
open WhirTableInput (Side passes parsed payload)
open WhirRootRegistration (root)
open WhirMultiProof (Quartic extValue)
open WhirAuxFork (Parent)
noncomputable section

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ)
    (spec : Spec p r) (msg : Message spec) (w : World) (log : List Observation)
    (a : Layout m r) (opened : ∀ i, ℕ → Block (a.tables.rows i) 1)
    (mask : ℕ → Block 4 1) (row : ℕ → K) (otp : Quartic) (veil : Fin 228 → Quartic)

def pack (tr : Trace) :=
  write a opened mask w (key tr.x)
    (wire pr grind base w ctx spec msg (layout a) (src a opened mask) row tr otp veil)

def Written (data : Payload a.tables) :=
  (msg.suffix = WhirVeilOffsets.suffix otp veil ∧ msg.rhs = extValue otp) ∧
  a.tables.desc = desc (layout a) (src a opened mask) w ∧
  covered pr grind base ctx fuel spec msg (layout a) (src a opened mask) row w log ∧
  ∀ tr, answer (mine pr grind base ctx fuel spec msg (layout a) (src a opened mask) row) w = some tr →
    Source (edge pr grind base) w ctx pr spec msg (layout a) (src a opened mask) row tr.x ∧
    data = pack pr grind base ctx spec msg w a opened mask row otp veil tr

theorem read (data : Payload a.tables)
    (h : Written pr grind base ctx fuel spec msg w log a opened mask row otp veil data) :
    Issued pr grind base ctx fuel spec msg (layout a) w log (WhirTableWire.wire a data) := by
  refine ⟨src a opened mask,row,otp,veil,h.1,h.2.2.1,?_⟩
  intro tr ok
  obtain ⟨source,rfl⟩ := h.2.2.2 tr ok
  exact ⟨source,decoded a opened mask w ctx (key tr.x) _ h.2.1 rfl⟩

theorem select (s : Side m) (pos : 0 < m) (z : Parent) (ok : passes s r (root z) = true)
    (h : ∃ opened mask row otp veil, Written pr grind base ctx fuel spec msg w log
      (parsed s r (root z) ok) opened mask row otp veil (s.data z)) :
    Issued pr grind base ctx fuel spec msg _ w log (payload s r pos z) := by
  obtain ⟨v,b,y,d,t,proof⟩ := h
  unfold payload WhirTableInput.groups
  rw [WhirTableInput.compiled _ _ _ pos ok]
  exact read pr grind base ctx fuel spec msg w log _ v b y d t _ proof

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteSerialized
