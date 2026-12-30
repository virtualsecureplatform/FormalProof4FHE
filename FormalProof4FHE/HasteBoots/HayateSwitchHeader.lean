module
public import FormalProof4FHE.HasteBoots.HayateSwitchFrames
public import FormalProof4FHE.HasteBoots.HayateSwitchChoice

@[expose] public section
/-! Initial statement and commitment metadata. The root names the base word
in the frozen cache. Both direct and chunked weight bindings give exactly
the same three chain transitions as the opening code. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open HayateGoldSix NativeFields

variable {S : Type} {d t : ℕ} {p : Plan K}
open HayateDesign

def Statement.frames (H : Hash) (s : Statement) : List Frame :=
  [⟨0,List.ofFn s.root⟩,
    match (prepare H s.mode s.weights).digest with
    | none => ⟨1,Wire.fields s.weights⟩
    | some h => ⟨13,List.ofFn h⟩,
    ⟨2,Wire.fields s.values⟩]

theorem Statement.quiet (H : Hash) (s : Statement) : calls (s.frames H) = 0 := by
  cases s with
  | mk _ _ mode _ _ => cases mode <;> rfl

theorem Statement.run (b : Registry) (role : Bool) (r : Digest) (m : Mode)
    (xs ys : List Sextic) :
    let s := Statement.mk (b.seed role) r m xs ys
    b.run role (s.frames b.hash) = s.start b.hash := by
  cases m <;> rfl

variable {g : Fin 6 → Goldilocks} {a : Setup} {i : Fin 6}

def statement (b : Registry) (role : Bool) (m : Metadata) (c : Claim i) : Statement :=
  ⟨b.seed role,m.roots 0,m.mode,(List.ofFn c.2.1).map sextic,(targetsOrder c.2.2).map sextic⟩

def logged (b : Registry) (s : Statement) : Prop := ∀ x ∈ s.inputs b.hash, b.has x


theorem logged_binding (b : Registry) (s t : Statement)
    (hs : logged b s) (ht : logged b t) (eq : s.start b.hash = t.start b.hash) : s = t := by
  apply Statement.binding _ _ _ _ eq
  apply b.no_clash
  intro x hx
  exact (List.mem_append.mp hx).elim (hs x) (ht x)

theorem sextic_list_inj : Function.Injective (List.map sextic) :=
  fun _ _ eq => (vector_sextic _).symm.trans ((congrArg (List.map value) eq).trans (vector_sextic _))

def headerCode (b : Registry) (role : Bool) (g : Fin 6 → Goldilocks) (a : Setup) (i : Fin 6) :
    Encoding Metadata (Claim i) where
  put m c := (statement b role m c).frames b.hash
  ok m c := c.1 = base b (plan (E := K) g a i) (m.roots 0) ∧ logged b (statement b role m c)
  len _ _ _ _ := rfl
  quiet _ _ := Statement.quiet _ _
  inject m c u d hc hd eq := by
    have e : (statement b role m c).start b.hash = (statement b role u d).start b.hash :=
      (Statement.run b role (m.roots 0) m.mode _ _).symm.trans
        ((congrArg (b.run role) eq).trans (Statement.run b role (u.roots 0) u.mode _ _))
    have same := logged_binding b _ _ hc.2 hd.2 e
    have root : m.roots 0 = u.roots 0 := congrArg Statement.root same
    refine Prod.ext (by rw [hc.1,hd.1,root]) (Prod.ext ?_ ?_)
    · exact List.ofFn_injective (sextic_list_inj (congrArg Statement.weights same))
    · exact targetsOrder_inj (sextic_list_inj (congrArg Statement.values same))
end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch
