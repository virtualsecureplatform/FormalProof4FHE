module
public import FormalProof4FHE.HasteBoots.WhirWireBounds

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirEnvelope
open InputIndexedOracle (Input)
open NativePrefixCodec (Codec product vector fixed usize)
open NativeByteCodec (digest)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw Quartic)
open WhirProofBytes (Vec Index Path Fields word index scalar poly)
open WhirPublicRounds (Poly)
open WhirAuxWire (Cross)
open NativeUsizeMessage (Usize)

def optional {A : Type} (c : Codec A) : Codec (Option A) where
  encode x := match x with
    | none => [0]
    | some a => 1 :: c.encode a
  read xs := match xs with
    | [] => none
    | b :: rest => match b.val with
      | 0 => some (none,rest)
      | 1 => (c.read rest).map fun p => (some p.1,p.2)
      | _ => none
  read_encode x tail := by
    cases x with
    | none => rfl
    | some a =>
      change (c.read (c.encode a ++ tail)).map _ = _
      rw [c.read_encode]
      rfl

abbrev Rows := Vec (Vec (Vec Raw))
abbrev Matrix := Vec (Vec Quartic)
abbrev Ext := Matrix × Path
abbrev Round := Digest × Quartic × Option Ext × Vec Poly × Usize
abbrev Header := Vec Digest × Vec Index × Vec Index
abbrev Body := Vec Poly × Rows × Vec Path × Vec Round × Vec Quartic × Option Ext × Usize
abbrev Mask := Digest × Quartic × Vec (Vec Raw) × Path
abbrev Shared := Header × Option Mask × Body
abbrev Zk := Digest × Quartic × Quartic × Quartic × Vec Quartic × Vec (Vec Raw) ×
  Path × Vec Quartic × Vec Quartic
abbrev Lift := Header × Matrix × Matrix × Body × Option Zk

def rows : Codec Rows := vector (vector (vector word))
def matrix : Codec Matrix := vector (vector scalar)
def ext : Codec Ext := product matrix (vector digest)
def round : Codec Round := product digest (product scalar (product (optional ext)
  (product (vector poly) usize)))
def header : Codec Header := product (vector digest) (product (vector index) (vector index))
def body : Codec Body := product (vector poly) (product rows (product (vector (vector digest))
  (product (vector round) (product (vector scalar) (product (optional ext) usize)))))
def mask : Codec Mask := product digest (product scalar
  (product (vector (vector word)) (vector digest)))
def shared : Codec Shared := product header (product (optional mask) body)
def zk : Codec Zk := product digest (product scalar (product scalar (product scalar
  (product (vector scalar) (product (vector (vector word)) (product (vector digest)
    (product (vector scalar) (vector scalar))))))))
def lift : Codec Lift := product header (product matrix (product matrix (product body (optional zk))))

/-- Matrix openings retain the runtime vector lengths for all six tags. -/
inductive Proof where
  | plain (p : Shared)
  | lifted (p : Rows × Lift)
  | deferredPlain (p : Vec Quartic × Shared)
  | deferredLifted (p : Vec Rows × Matrix × Lift)
  | blinded (p : Vec Quartic × Quartic × Shared)
  | blindedLifted (p : Vec Rows × Matrix × Quartic × Lift)

def c1 := product rows lift
def c2 := product (vector scalar) shared
def c3 := product (vector rows) (product matrix lift)
def c4 := product (vector scalar) (product scalar shared)
def c5 := product (vector rows) (product matrix (product scalar lift))

def codec : Codec Proof where
  encode p := match p with
    | .plain a => 0 :: shared.encode a
    | .lifted a => 1 :: c1.encode a
    | .deferredPlain a => 2 :: c2.encode a
    | .deferredLifted a => 3 :: c3.encode a
    | .blinded a => 4 :: c4.encode a
    | .blindedLifted a => 5 :: c5.encode a
  read xs := match xs with
    | [] => none
    | b :: rest => match b.val with
      | 0 => (shared.read rest).map fun p => (.plain p.1,p.2)
      | 1 => (c1.read rest).map fun p => (.lifted p.1,p.2)
      | 2 => (c2.read rest).map fun p => (.deferredPlain p.1,p.2)
      | 3 => (c3.read rest).map fun p => (.deferredLifted p.1,p.2)
      | 4 => (c4.read rest).map fun p => (.blinded p.1,p.2)
      | 5 => (c5.read rest).map fun p => (.blindedLifted p.1,p.2)
      | _ => none
  read_encode p tail := by
    cases p <;> simp [Codec.read_encode]

theorem exact_read (bytes : Input) (p : Proof) :
    NativeExactCodec.read codec bytes = some p ↔ codec.encode p = bytes :=
  NativeExactCodec.read_iff _ _ _

open WhirForkVerifier (Wire pipeline)
open WhirWireRecovery (Fits extract recover)
variable {k : ℕ}

open WhirGateWire (Four)
open WhirForkExecution (Gate)
open WhirAuxFork (Parent)

def fourEquiv : (Quartic × Quartic × Quartic × Quartic) ≃ Four where
  toFun x := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  invFun f := (f 0,f 1,f 2,f 3)
  left_inv _ := rfl
  right_inv p := by funext i; fin_cases i <;> rfl

/-- Both the cubic struct and terminal array have no vector length. -/
def four := NativePrefixCodec.transport
  (product scalar (product scalar (product scalar scalar))) fourEquiv

def gateEquiv : (Quartic × (Fin k → Four) × Four) ≃ Gate k where
  toFun x := ⟨x.1,x.2.1,x.2.2⟩
  invFun g := (g.y,g.polys,g.sent)
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Roots := Digest × Digest
abbrev Aux (n : ℕ) := Roots × Gate n × Cross × Fields

def roots (a : Parent) : Roots := (a.fields.2.2.2.1,a.fields.2.2.2.2.2.2)

variable (hk : k < 2^64)
def batch : Codec (Aux k) := product (product digest digest)
  (product (NativePrefixCodec.transport (product scalar (product (fixed four k hk) four)) gateEquiv)
    (product (fixed scalar 12 (by decide)) WhirProofBytes.codec))

def install (w : Wire k) (x : Aux k) : Roots × Wire k :=
  (x.1,{ WhirProofBytes.install w x.2.2.2 with gates := x.2.1, cross := x.2.2.1 })

def read (w : Wire k) (bytes : Input) :=
  (NativeExactCodec.read (batch hk) bytes).map (install w)

def fields (r : Roots) (p : Wire k) (h : Fits p.proof) : Aux k :=
  (r,p.gates,p.cross,extract p h)

theorem roundtrip (r : Roots) (p w : Wire k) (h : Fits p.proof) :
    read hk w ((batch hk).encode (fields r p h)) =
      some (r,{ p with mult := w.mult, flags := w.flags }) := by
  rw [read,NativeExactCodec.read_encode,Option.map_some]
  exact congrArg (fun v : Wire k => some (r,{ v with mult := w.mult, flags := w.flags, cross := p.cross, gates := p.gates })) (recover p h)

theorem canonical {w p : Wire k} {bytes : Input} {r : Roots}
    (ok : read hk w bytes = some (r,p)) :
    ∃ h : Fits p.proof, (batch hk).encode (fields r p h) = bytes := by
  obtain ⟨⟨a,b,c,x⟩,eq,hit⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
  refine ⟨WhirWireRecovery.fits x,?_⟩
  change (batch hk).encode (a,b,c,extract (WhirProofBytes.install w x) (WhirWireRecovery.fits x)) = _
  rw [WhirWireRecovery.inverse]
  exact NativeExactCodec.read_sound _ _ _ eq

open WhirSharedMachine (history)
open WhirForkPath (Public)
open WhirForkExecution (Check)
open OracleProgramMachine (step)
open WhirOodBinding (Auxiliary)
open WhirWireBounds (after accepted)
open InputIndexedOracle NativeTranscript
variable {S R : Type} {q g n m : ℕ} [NeZero k] {aux : Auxiliary S R q g}
  {w : World} (pr : Digest) (pub : Public n m k) (before : Check (Parent × Wire k)) (fuel : ℕ)

/-- The two roots are taken from the actual parent finish frame.
Only the earlier multiplicity messages and representation flags are external. -/
theorem machine (a : Parent) (p : Wire k) (o : WhirForkVerifier.Output k)
    (done : (history step q (pipeline pr pub before fuel (after pub fuel aux)) w).1 =
      .inr (some (a,p,o))) :
    ∃! bytes, ∀ template : Wire k, read hk template bytes =
      some (roots a,{ p with mult := template.mult, flags := template.flags }) := by
  obtain ⟨_,mid,tail⟩ :=
    WhirForkVerifier.segment pr pub q before fuel (after pub fuel aux) w a p o done
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a p step _ q mid
  have h := accepted acc.prepared tail
  refine ⟨(batch hk).encode (fields (roots a) p h),fun t => roundtrip hk (roots a) p t h,?_⟩
  intro xs hit
  have eq : read hk p xs = some (roots a,p) := hit p
  obtain ⟨_,e⟩ := canonical hk eq
  exact e.symm

/-- Number of cubic rounds after padding to at least four gates. -/
def gateVars (a : Parent) := Nat.clog 2 (max 4 a.fields.2.2.1.val)

theorem gateBound (a : Parent) : gateVars a < 2^64 := by
  have h : gateVars a ≤ 64 :=
    Nat.clog_le_of_le_pow (max_le (by decide) a.fields.2.2.1.isLt.le)
  omega

/-- Reject a different circuit height or either mismatched commitment. -/
def readFor (a : Parent) (t : Wire k) (bytes : Input) : Option (Wire k) :=
  if h : k = gateVars a then
    (read (h.symm ▸ gateBound a) t bytes).bind fun v =>
      if v.1 = roots a then some v.2 else none
  else none

omit [NeZero k] in
theorem readFor_iff (a : Parent) (t p : Wire k) (bytes : Input) :
    readFor a t bytes = some p ↔
      ∃ hk : k < 2^64, k = gateVars a ∧ read hk t bytes = some (roots a,p) := by
  unfold readFor
  split
  · rename_i e
    constructor
    · intro ok
      obtain ⟨⟨r,v⟩,eq,hit⟩ := Option.bind_eq_some_iff.mp ok
      split at hit
      · rename_i hr
        exact ⟨e.symm ▸ gateBound a,e,eq.trans (congrArg some (Prod.ext hr (Option.some.inj hit)))⟩
      · contradiction
    · rintro ⟨_,_,hit⟩
      rw [hit]
      simp
  · simp_all

theorem parent_machine (a : Parent) (p : Wire k) (o : WhirForkVerifier.Output k)
    (done : (history step q (pipeline pr pub before fuel (after pub fuel aux)) w).1 =
      .inr (some (a,p,o))) :
    (∃! bytes, ∀ t : Wire k, readFor a t bytes =
      some { p with mult := t.mult, flags := t.flags }) ↔ k = gateVars a := by
  constructor
  · rintro ⟨xs,hit,_⟩
    obtain ⟨_,e,_⟩ := (readFor_iff a p _ xs).mp (hit p)
    exact e
  · intro e
    have h : k < 2^64 := e.symm ▸ gateBound a
    obtain ⟨xs,hit,unique⟩ := machine h pr pub before fuel a p o done
    refine ⟨xs,fun t => (readFor_iff _ _ _ _).mpr ⟨h,e,hit t⟩,?_⟩
    intro ys ok
    apply unique
    intro t
    obtain ⟨_,_,ht⟩ := (readFor_iff _ _ _ _).mp (ok t)
    exact ht

end FormalProof4FHE.HasteBoots.WhirEnvelope
