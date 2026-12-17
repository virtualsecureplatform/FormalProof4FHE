module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePayload
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePBS

@[expose] public section
/-! Supply both compact main proofs from the polynomial and table data at the selected digest. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteConstruct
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
open WhirHonestCompleteSerialized (pack Written)
open WhirHonestCompleteRows (Encoded source)
open WhirHonestCompletePayload (produce written)
open WhirHonestCompletePair (Supplied)
open WhirMainStages (bits)
open WhirRootRegistration (packets)
open WhirLogSelection (Case)
noncomputable section

variable {S R : Type} {q g m p r : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (ctx : Digest) (fuel : ℕ)
    (spec : Spec p r) (msg : Message spec) (w : World) (log : List Observation)
    (s : Side m) (z : Parent)

def Generated :=
  ∃ ok : passes s r (root z) = true,
    let a := parsed s r (root z) ok
    ∃ (opened : ∀ i, ℕ → Block (a.tables.rows i) 1) (mask : ℕ → Block 4 1)
      (row : ℕ → K) (otp : Quartic) (veil : Fin 228 → Quartic) (fallback : Payload a.tables),
      (msg.suffix = WhirVeilOffsets.suffix otp veil ∧ msg.rhs = extValue otp) ∧
      a.tables.desc = desc (layout a) (src a opened mask) w ∧
      Encoded pr w spec msg (layout a) (src a opened mask) row ∧
      covered pr grind base ctx fuel spec msg (layout a) (src a opened mask) row w log ∧
      s.data z = (produce pr grind base ctx fuel spec msg w a opened mask row otp veil).getD fallback

theorem installed (pos : 0 < m) (h : Generated pr grind base ctx fuel spec msg w log s z) :
    Issued pr grind base ctx fuel spec msg _ w log (payload s r pos z) := by
  obtain ⟨ok,o,b,v,d,t,f,frame,roots,enc,sub,eq⟩ := h
  apply WhirHonestCompleteSerialized.select pr grind base ctx fuel spec msg w log s pos z ok
  refine ⟨o,b,v,d,t,?_⟩
  rw [eq]
  exact written _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame roots enc sub

variable (c : Case) (left right : List Observation)

structure Both : Prop where
  br : Generated c.d (bits c.pow18) c.x c.lc c.fuel _ (packets c.reg z).left.payload w left c.left z
  ks : Generated c.d (bits c.pow18) c.y c.rc c.fuel _ (packets c.reg z).right.payload w right c.right z

theorem pair (hl : 0 < c.gl) (hr : 0 < c.gr) (h : Both w z c left right) :
    Supplied c hl hr z w left right :=
  ⟨installed _ _ _ _ _ _ _ _ _ _ _ hl h.br,installed _ _ _ _ _ _ _ _ _ _ _ hr h.ks⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteConstruct
