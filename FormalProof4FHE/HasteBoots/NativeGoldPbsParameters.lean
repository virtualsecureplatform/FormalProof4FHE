module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsSetupWire
public import FormalProof4FHE.HasteBoots.ClassicalGoldRoleBundle
@[expose] public section

/-! The seventeen original PBS parameter borrows and public-key adapters.
Context computations retain native order and repetitions; key roots are
borrowed only after recomputing and matching the expected public context. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsParameters
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeSharedLookupParent (Oracle)
open OracleProgram (Program bind run)
open InputIndexedOracle (World)
open ClassicalGoldRoleBundle (Bundle Stage)

abbrev Roles := Fin 17 → Parameters Stored

def stages : Fin 17 → Stage := ![.coefficients,.evaluations,.key,.inputs,.borrows,.helper,
  .accumulator 0,.accumulator 1,.accumulator 2,.accumulator 3,.monomial,
  .finalCoefficients,.finalEvaluations,.finalKey,.finalInput,.finalBorrows,.finalHelper]

def retained (bundle : Bundle) : Roles := fun index => ClassicalGoldRoleBundle.parameters bundle (stages index)

def main (pp : Roles) : List (Parameters Stored) := [pp 0,pp 1,pp 2,pp 3,pp 4,pp 10,pp 6,pp 7,pp 8,pp 9]
def finalSources (pp : Roles) : List (Parameters Stored) := [pp 11,pp 12,pp 14,pp 15]
def setupRoles (pp : Roles) : List (Parameters Stored) := [pp 2,pp 5,pp 13,pp 16]

def collect : List (Parameters Stored) → Program (Option (List Digest))
  | [] => .pure (some [])
  | parameters :: rest => bind (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) (fun digest =>
      match digest with
      | none => .pure none
      | some digest => bind (collect rest) (fun tail => .pure (tail.map (digest :: ·))))

def contexts (pp : Roles) : Program (Option (Vector Digest)) :=
  bind (collect (List.ofFn pp)) (fun digests => match digests with
    | none => .pure none
    | some digests => if fits : digests.length < 2^64 then .pure (some ⟨digests,fits⟩) else .pure none)

def publicSources (parameters : Parameters Stored) (roots : Vector Digest) : Vector (Oracle Stored) :=
  ⟨roots.val.map (fun root => ⟨parameters,root⟩),by simpa only [List.length_map] using roots.property⟩

def publicKey (parameters : Parameters Stored) (expected : Digest) (roots : Vector Digest) : Program (Option (Vector (Oracle Stored))) :=
  bind (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) (fun digest =>
    match digest with
    | none => .pure none
    | some digest => .pure (if digest = expected then some (publicSources parameters roots) else none))

def contextInput (parameters : Parameters Stored) : InputIndexedOracle.Input :=
  (NativeBrakedownContext.input NativeGoldBlockCode.description.row parameters).get (by rfl)

theorem context_exact (parameters : Parameters Stored) (world : World) :
    (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run =
      (some (InputIndexedOracle.sha512 world (contextInput parameters)),
        [.hash (contextInput parameters) (List.ofFn (InputIndexedOracle.sha512 world (contextInput parameters)))]) :=
  NativeBrakedownContext.context_success _ _ _ rfl world

theorem original_roles (pp : Roles) : List.ofFn pp =
    [pp 0,pp 1,pp 2,pp 3,pp 4,pp 5,pp 6,pp 7,pp 8,pp 9,pp 10,pp 11,pp 12,pp 13,pp 14,pp 15,pp 16] := rfl

theorem collect_order (parameters : List (Parameters Stored)) (world : World) (digests : List Digest)
    (computed : (run (collect parameters) world).run.1 = some digests) :
    List.Forall₂ (fun parameter digest =>
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameter) world).run.1 = some digest) parameters digests := by
  induction parameters generalizing digests with
  | nil => cases Option.some.inj computed; exact .nil
  | cons parameter rest ih =>
      simp only [collect,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
      cases found : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameter) world).run.1 with
      | none => simp only [found,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some digest =>
          simp only [found,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
          obtain ⟨tail,later,same⟩ := Option.map_eq_some_iff.mp computed
          cases same
          exact .cons found (ih tail later)

theorem contexts_origin (pp : Roles) (world : World) (digests : Vector Digest)
    (computed : (run (contexts pp) world).run.1 = some digests) :
    digests.val.length = 17 ∧ List.Forall₂ (fun parameter digest =>
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameter) world).run.1 = some digest) (List.ofFn pp) digests.val := by
  simp only [contexts,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases collected : (run (collect (List.ofFn pp)) world).run.1 with
  | none => simp only [collected,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some output =>
      simp only [collected] at computed
      split at computed
      · have same := Option.some.inj computed
        cases same
        have ordered := collect_order (List.ofFn pp) world output collected
        exact ⟨by simpa only [List.length_ofFn] using ordered.length_eq.symm,ordered⟩
      · cases computed

theorem public_origin (parameters : Parameters Stored) (expected : Digest) (roots : Vector Digest)
    (world : World) (sources : Vector (Oracle Stored))
    (computed : (run (publicKey parameters expected roots) world).run.1 = some sources) :
    (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.1 = some expected ∧
      sources = publicSources parameters roots := by
  simp only [publicKey,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases found : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row parameters) world).run.1 with
  | none => simp only [found,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some digest =>
      simp only [found,run,CanonicalTranscriptSampler.run_pure] at computed
      split at computed
      · rename_i same
        subst digest
        exact ⟨rfl,(Option.some.inj computed).symm⟩
      · cases computed

theorem public_getter (parameters : Parameters Stored) (roots : Vector Digest) (index : Fin roots.val.length) :
    (publicSources parameters roots).val[index.val]? = some ⟨parameters,roots.val.get index⟩ := by
  simp only [publicSources,List.getElem?_map,List.getElem?_eq_getElem index.isLt,Option.map_some]
  rfl

theorem retained_getter (bundle : Bundle) (index : Fin 17) :
    retained bundle index = (ClassicalGoldRoleBundle.entry bundle (ClassicalGoldRoleBundle.roleIndex (stages index))).initialized.parameters := rfl

end FormalProof4FHE.HasteBoots.NativeGoldPbsParameters
