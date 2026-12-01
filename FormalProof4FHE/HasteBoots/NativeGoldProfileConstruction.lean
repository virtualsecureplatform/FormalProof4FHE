module
public import FormalProof4FHE.HasteBoots.NativeGoldProfileWire
public import FormalProof4FHE.HasteBoots.NativeGoldPbsValidation
import all Init.Data.String.Defs
@[expose] public section

/-! Literal Goldilocks/degree-three `new_atomic_columns` descriptor guards.
Native backend parameter allocation remains the existing retained constructor;
this descriptor never supplies an independent geometry/security certificate. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction
open ClassicalGoldDescriptor (Backend Specification RoleDescription)
open NativeGoldProfileWire (Profile Wide widen)
open NativePrefixCodec (Vector)
open InputIndexedOracle (Byte)

def fragmented (backend : Backend) : Bool := match backend with
  | .fragmentedPipfri | .fragmentedPipfriVirtual => true
  | _ => false

def roleValid (specification : Specification) (index : Fin 4) : Bool :=
  let role := specification.roles index
  let width := (specification.roles 0).width
  if role.width.val = 0 ∨ role.queries.val = 0 ∨
      (index.val%2 = 0 ∧ role.width ≠ width) ∨
      (index.val%2 = 1 ∧ role.width ≠ width ∧ role.width.val ≠ 3) then false
  else if role.numVariables.val ≥ 64 then false
  else if 2^role.numVariables.val*role.width.val*specification.blowup.val ≥ 2^64 then false
  else
    let row := match specification.backend with
      | .brakedown => match role.leftVariables,role.blockWidth with
        | some left,some block => decide (left.val ≤ role.numVariables.val ∧ 0 < block.val)
        | _,_ => false
      | _ => role.leftVariables.isNone && role.blockWidth.isNone
    row && (!fragmented specification.backend || decide (role.width = width))

def atomicValid (specification : Specification) : Bool :=
  (List.ofFn specification.roles).all (fun role => decide (role.queries.val*8 < 2^63))

def packingValid (specification : Specification) : Bool :=
  NativeGoldPbsValidation.power (specification.roles 0).width.val &&
    decide (3 ≤ (specification.roles 0).width.val) && decide (2 ≤ specification.blowup.val) &&
    NativeGoldPbsValidation.power specification.blowup.val

def fragmentsValid (specification : Specification) : Bool :=
  if fragmented specification.backend then match specification.fragmentVariables with
    | none => false
    | some cap => decide (0 < cap.val ∧ cap.val < 64)
  else specification.fragmentVariables.isNone

def basisProducts : Vector Wide :=
  ⟨NativeGoldProfileBasis.products.val.map widen,by simpa only [List.length_map] using NativeGoldProfileBasis.products.property⟩
def merkleSuite : Vector Byte := ⟨NativeTranscript.utf8 "sha512-v1",by decide +kernel⟩
def transcriptSuite : Vector Byte :=
  ⟨NativeTranscript.utf8 "framed-shake256-canonical-rejection-atomic-columns-v5",by decide +kernel⟩

def description (specification : Specification) : Profile :=
  ⟨5,specification,NativeBrakedownContext.modulus,3,basisProducts,merkleSuite,transcriptSuite⟩

inductive Error where | atomicBytes | packing | role | fragments
  deriving DecidableEq

def build (specification : Specification) : Except Error Profile :=
  if !atomicValid specification then .error .atomicBytes else
  if !packingValid specification then .error .packing else
  if !(List.ofFn (fun index : Fin 4 => roleValid specification index)).all id then .error .role else
  if !fragmentsValid specification then .error .fragments else .ok (description specification)

def fieldValid (profile : Profile) : Bool :=
  decide (profile.prime = NativeBrakedownContext.modulus) && decide (profile.extensionDegree.val = 3) &&
    decide (profile.basisProducts = basisProducts)

theorem build_spec (specification : Specification) (profile : Profile) (computed : build specification = .ok profile) :
    profile = description specification ∧ atomicValid specification = true ∧ packingValid specification = true ∧
      (∀ index, roleValid specification index = true) ∧ fragmentsValid specification = true := by
  unfold build at computed
  split at computed
  · cases computed
  · rename_i atomic
    split at computed
    · cases computed
    · rename_i packing
      split at computed
      · cases computed
      · rename_i roles
        split at computed
        · cases computed
        · rename_i fragments
          cases Except.ok.inj computed
          refine ⟨rfl,by simpa using atomic,by simpa using packing,?_,by simpa using fragments⟩
          have all : (List.ofFn (fun index : Fin 4 => roleValid specification index)).all id = true := by
            cases value : (List.ofFn (fun index : Fin 4 => roleValid specification index)).all id with
            | false => simp only [value,Bool.not_false] at roles; exact (roles True.intro).elim
            | true => rfl
          intro index
          exact (List.all_eq_true.mp all) _ (List.mem_ofFn.mpr ⟨index,rfl⟩)

theorem description_field (specification : Specification) : fieldValid (description specification) = true := by
  change (true && true && true) = true
  rfl

theorem constructed_field (specification : Specification) (profile : Profile) (computed : build specification = .ok profile) :
    fieldValid profile = true := by
  rw [(build_spec specification profile computed).1]
  exact description_field specification

theorem basis_length : basisProducts.val.length = 27 := by rw [basisProducts,List.length_map]; rfl
theorem basis_small : ∀ value ∈ basisProducts.val, value.val < 8 := by
  intro value member
  obtain ⟨word,present,same⟩ := List.mem_map.mp member
  subst value
  exact NativeGoldProfileBasis.products_small word present

end FormalProof4FHE.HasteBoots.NativeGoldProfileConstruction
