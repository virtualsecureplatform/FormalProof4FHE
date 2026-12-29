module
public import FormalProof4FHE.HasteBoots.HayateRustRoles

@[expose] public section
/-!
# Arbitrary submitted proofs at the released classical entry points

The quantifier ranges over values returned by an arbitrary decoder. For
each accepting execution the same setup, nested payloads, table mapper,
and resolved public program are used throughout. A model interprets calls
outside the translated control graph. The theorem exposes these primitive
calls so their semantics can be discharged separately.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustAccepted

open HayateRustCalls HayateRustEntry HayateRustRoles HayateRustSource

variable {α : Type} {m : Model α} {a : Call α}

inductive Surface where
  | direct16
  | batch16
  | nand17
  | wired17
  deriving DecidableEq, Repr

def Surface.id : Surface → Nat
  | .direct16 => v16.id
  | .batch16 => batch16.id
  | .nand17 => v17.id
  | .wired17 => wired.id

def Surface.kind : Surface → Entry
  | .direct16 => .direct16
  | .batch16 => .batch
  | .nand17 | .wired17 => .general17

def submitted (s : Surface) (proof : Value α) :=
  match s with
  | .wired17 => proof.get 1
  | _ => proof

def Mapped (model : Model α) (cfg statements out : Value α) :=
  ∃ c, model.primitive nandStatements c ∧ c.arg 0 = cfg ∧
    c.arg 1 = statements ∧ c.arg 2 = model.named fromNand ∧ c.out = out

def Resolved (model : Model α) (program gateOutputs width statements : Value α) :=
  ∃ c, model.primitive resolver c ∧ c.arg 0 = program ∧ c.arg 1 = gateOutputs ∧
    c.arg 2 = width ∧ c.out = statements

def Prepared (model : Model α) (s : Surface)
    (cfg publicData proof vector : Value α) : Prop :=
  match s with
  | .direct16 | .batch16 => vector = publicData
  | .nand17 => Mapped model cfg publicData vector
  | .wired17 => ∃ statements,
      Resolved model publicData (proof.get 0) (cfg.get 1) statements ∧
      Mapped model cfg statements vector

theorem routed (s : Surface) (ok : Accepted m s.id a) :
    ∃ b, Accepted m s.kind.outer b ∧ b.arg 0 = a.arg 0 ∧ b.arg 1 = a.arg 1 ∧
      Prepared m s (((a.arg 1).get 2).get 0) (a.arg 2) (a.arg 3) (b.arg 2) ∧
      b.arg 3 = submitted s (a.arg 3) := by
  cases s with
  | direct16 | batch16 => exact ⟨a,ok,rfl,rfl,rfl,rfl⟩
  | nand17 =>
    obtain ⟨x,b,hx,hc,hs,hf,pass,h0,h1,h2,h3⟩ := converted ok
    exact ⟨b,pass,h0,h1,⟨x,hx,hc,hs,hf,h2.symm⟩,h3⟩
  | wired17 =>
    obtain ⟨r,y,hr,r0,r1,r2,hy,y0,y1,y2,y3⟩ := resolved ok
    obtain ⟨x,b,hx,hc,hs,hf,pass,h0,h1,h2,h3⟩ := converted hy
    rw [y1] at hc
    exact ⟨b,pass,h0.trans y0,h1.trans y1,
      ⟨r.out,⟨r,hr,r0,r1,r2,rfl⟩,x,hx,hc,hs.trans y2,hf,h2.symm⟩,h3.trans y3⟩

structure Evidence (model : Model α) (s : Surface)
    (bundle setup publicData proof : Value α) (inner : Call α) : Prop where
  prepared : Prepared model s ((setup.get 2).get 0) publicData proof (inner.arg 2)
  entry : Enters model s.kind bundle setup (inner.arg 2) (submitted s proof) inner
  roles : Roles model s.kind (inner.arg 0) (setup.get 2) ((submitted s proof).get 1)
  openings : Parameters (inner.arg 0) →
    Both model s.kind (inner.arg 0) ((submitted s proof).get 1)

theorem accepted (s : Surface) (ok : Accepted m s.id a) :
    ∃ inner, Evidence m s (a.arg 0) (a.arg 1) (a.arg 2) (a.arg 3) inner := by
  obtain ⟨b,hb,h0,h1,pre,h3⟩ := routed s ok
  obtain ⟨c,entry⟩ := enters s.kind hb
  rw [h0,h1,h3] at entry
  have r := roles s.kind entry.accepted
  rw [entry.setupArg,entry.payloadArg] at r
  exact ⟨c,entry.statementsArg.symm ▸ pre,entry.statementsArg.symm ▸ entry,r,r.both⟩


/-- The benchmark's four fully instantiated wrappers. Charon resolves calls
by definition ID, including the trait forwards within the verifier. -/
def Surface.compiled : Surface → Nat
  | .direct16 => callDirect.id
  | .batch16 => callBatch.id
  | .nand17 => callPrefix.id
  | .wired17 => callWired.id

theorem forwarding (s : Surface) (ok : Accepted m s.compiled a) :
    ∃ c, Accepted m s.id c ∧ c.arg 0 = a.arg 0 ∧ c.arg 1 = a.arg 1 ∧
      c.arg 2 = a.arg 2 ∧ c.arg 3 = a.arg 3 := by
  obtain ⟨_,h⟩ := ok.required
  cases s <;> (
    obtain ⟨c,⟨_,_,args⟩,sent⟩ := h.one 0 1 rfl
    exact ⟨c,sent,args.1,args.2.1,args.2.2.1,args.2.2.2.1⟩)

theorem compiled (s : Surface) (ok : Accepted m s.compiled a) :
    ∃ inner, Evidence m s (a.arg 0) (a.arg 1) (a.arg 2) (a.arg 3) inner := by
  obtain ⟨c,pass,h₀,h₁,h₂,h₃⟩ := forwarding s ok
  rw [←h₀,←h₁,←h₂,←h₃]
  exact accepted s pass

/-- Success of any decoder followed by a successful execution on the
    decoded object. The decoder may accept multiple encodings or be
    nondeterministic. No link between the object and an honest prover
    is required. -/
def Accepts {Bytes : Type} (model : Model α) (s : Surface)
    (decode : Bytes → Value α → Prop) (bundle setup publicData : Value α) (bs : Bytes) :=
  ∃ c, decode bs (c.arg 3) ∧ c.arg 0 = bundle ∧ c.arg 1 = setup ∧
    c.arg 2 = publicData ∧ Accepted model s.id c

theorem arbitrary {Bytes : Type} {s : Surface} {decode : Bytes → Value α → Prop}
    {bundle setup publicData : Value α} {bs : Bytes}
    (ok : Accepts m s decode bundle setup publicData bs) :
    ∃ proof inner, decode bs proof ∧ Evidence m s bundle setup publicData proof inner := by
  obtain ⟨a,dec,rfl,rfl,rfl,pass⟩ := ok
  obtain ⟨c,h⟩ := accepted s pass
  exact ⟨a.arg 3,c,dec,h⟩

end FormalProof4FHE.HasteBoots.HayateRustAccepted
