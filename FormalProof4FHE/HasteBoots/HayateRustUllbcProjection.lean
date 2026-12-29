module
public import FormalProof4FHE.HasteBoots.HayateRustUllbc

@[expose] public section
/-!
# Projection from the typed normal ULLBC syntax to the verifier instructions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcProjection

open HayateRustMir (Statement Callee Terminator SiteRef Block)
open HayateRustUllbc
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


structure Layout where
  resultDecl : Nat → Bool
  resultType : Nat → Bool
  boolean : Nat
  isize : Nat
  unsigned : Size → Nat

/-- Analysis labels name the calls monitored by the verifier model.
    The raw block keeps the underlying instructions separately. -/
inductive Hook
  | off
  | visit (ref : SiteRef)
  | call (ref : SiteRef)
  | predicate (ref : SiteRef)
  | worker (ref job : SiteRef)
  | comparison (ref : SiteRef)
  | result (ref : SiteRef)
  | trailer (ref : SiteRef)
def assignment (abi : Layout) (hook : Hook) (last : Bool) (dst : Place)
    (rhs : Value) : Statement :=
  let d := dst.base.getD 0
  match dst.direct with
  | none => .other d
  | some slot =>
    match rhs with
    | .use x _ => match x.direct with
      | some src => .use slot src
      | none => .other slot
    | .discriminant p => match p.direct with
      | some src => .discriminant slot src
      | none => .other slot
    | .aggregate (.data idx (some v)) _ =>
      if abi.resultDecl idx then .result slot v else .other slot
    | .binary .ne _ _ => match hook with
      | .comparison ref => if last then .ne slot ref else .other slot
      | _ => .other slot
    | _ => .other slot
def lower (abi : Layout) (hook : Hook) (last : Bool) : Step → Option Statement
  | .dead _ | .mention _ => none
  | .live d => some (.live d)
  | .assign dst rhs => some (assignment abi hook last dst rhs)

def statements (abi : Layout) (hook : Hook) : List Step → List Statement
  | [] => []
  | st :: rest =>
    match lower abi hook rest.isEmpty st with
    | none => statements abi hook rest
    | some s => s :: statements abi hook rest

def regular (inv : Invocation) : Callee :=
  let name := inv.func.path
  if name == "core::result::impl::from_residual" then .residual else
  match inv.args.head?.bind Operand.direct with
  | none => .other
  | some src =>
    if name == "core::result::impl::expect" || name == "core::result::impl::unwrap" then .unwrap src
    else if name == "core::result::impl::branch" then .branch src
    else if name == "core::result::impl::map" || name == "core::result::impl::map_err" ||
        name == "core::result::impl::inspect" then .map src
    else .other

def callee (abi : Layout) (hook : Hook) (inv : Invocation) : Callee :=
  match inv.dest.direct with
  | none => .other
  | some _ => match hook with
    | .visit ref => .visit ref
    | .worker ref job => .parallel ref job
    | .call ref =>
      if abi.resultType inv.dest.ty then .result ref else .expectFalse ref
    | .predicate ref => .expectTrue ref
    | _ => regular inv
def terminator (abi : Layout) (hook : Hook) : End → Terminator
  | .ret =>
    .ret (match hook with | .result ref => some ref | _ => none)
  | .abort _ => .abort
  | .jump j => .jump j
  | .drop _ _ j _ => .drop j
  | .check _ _ _ j _ => .assertOk j
  | .call inv j _ => .invoke (inv.dest.base.getD 0) (callee abi hook inv) j
  | .bool cond y n =>
    .bool (cond.direct.getD 0) y n (match hook with | .trailer ref => some ref | _ => none)
  | .switchInt cond cases fallback => .switchInt (cond.direct.getD 0) cases fallback

/-- The serial and probe fields of a projected block are analysis
    metadata. No projected statement or edge is an input here. -/
structure Code where
  number : Nat
  statements : List Statement
  endOp : Terminator

def view (bb : Block) : Code := ⟨bb.number,bb.statements,bb.endOp⟩

def compile (abi : Layout) (hooks : Nat → Hook) (bb : BasicBlock) : Code :=
  ⟨bb.number,statements abi (hooks bb.number) bb.body,terminator abi (hooks bb.number) bb.exit⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcProjection
