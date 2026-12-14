module
public import FormalProof4FHE.HasteBoots.WhirTableAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTableInput
open NativeRootMessage (Digest)
open WhirTableSlots (Tables Valid key count slot members)
open WhirTableWire (Layout layout Payload wire)
open WhirLiftCache (Groups)
open WhirRootRegistration (root)
open WhirAuxFork (Parent)
noncomputable section

variable {g r : ℕ}

/-- Finite checks on the declared table metadata, before assigning rows. -/
def test (t : Tables g) (cap r : ℕ) : Bool :=
  decide (0 < g ∧ (∑ i, t.rows i) = r ∧
    (∀ i, 0 < t.rows i ∧ t.rows i ≤ cap) ∧
    (∀ i, slot t i < count t i) ∧
    (∀ i j, key t i = key t j → count t i = count t j) ∧
    (∀ i j, key t i = key t j → slot t i = slot t j → i = j) ∧
    (∀ i, (members t i).card = count t i))

theorem test_iff (t : Tables g) (cap r : ℕ) :
    test t cap r = true ↔ Valid t cap ∧ (∑ i, t.rows i) = r := by
  rw [test, decide_eq_true_eq]
  constructor
  · rintro ⟨ne,total,sizes,range,agree,distinct,full⟩
    exact ⟨⟨ne,sizes,range,agree,distinct,full⟩,total⟩
  · rintro ⟨v,total⟩
    exact ⟨v.nonempty,total,v.sizes,v.range,v.agree,v.distinct,v.full⟩

structure Side (g : ℕ) where
  tables : Digest → Tables g
  cap : ℕ
  data : (a : Parent) → Payload (tables (root a))

variable (s : Side g) (r : ℕ) (d : Digest)

def passes := test (s.tables d) s.cap r

def parsed (h : passes s r d = true) : Layout g r :=
  let v := (test_iff _ _ _).mp h
  ⟨s.tables d,s.cap,v.1,v.2⟩

/-- Only the metadata at the selected digest must pass. Totalize the
machine on malformed alternatives without searching any other digest. -/
def compile (pos : 0 < g) :
    Σ G : Groups g r, Payload (s.tables d) → WhirMainWire.Wire G :=
  if h : passes s r d = true then
    ⟨layout (parsed s r d h),wire (parsed s r d h)⟩
  else
    ⟨⟨fun i => ⟨(s.tables d).ctx,(s.tables d).commit i,r⟩,fun j => ⟨⟨0,pos⟩,j⟩⟩,
      fun v => ⟨v.otp,v.tail,v.first,
        ⟨fun _ _ _ _ => 0,(s.tables d).desc,fun _ => [],v.mask,v.aux⟩,
        v.tree,v.values,v.quot,v.second,v.op1,v.third,v.op2,v.polys,v.proof⟩⟩

theorem compiled (pos : 0 < g) (h : passes s r d = true) :
    compile s r d pos = ⟨layout (parsed s r d h),wire (parsed s r d h)⟩ := by
  rw [compile]; split <;> simp_all

def groups (pos : 0 < g) (x : Digest) := (compile s r x pos).1

def payload (pos : 0 < g) (a : Parent) : WhirMainWire.Wire (groups s r pos (root a)) :=
  (compile s r (root a) pos).2 (s.data a)

end
end FormalProof4FHE.HasteBoots.WhirTableInput
