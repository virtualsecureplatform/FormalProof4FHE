module
public import FormalProof4FHE.HasteBoots.CheckpointRecordErasure
public import FormalProof4FHE.HasteBoots.PackedPBSRecordingScope
@[expose] public section

/-! Prover/provider/scheduler callbacks retain unrestricted private and hash
queries. Ghost checkpoint records belong to the enclosing trusted verifier.
All callback erasures preserve the canonical private/hash semantics. -/
namespace FormalProof4FHE.HasteBoots.PrivateHashCallbacks
open CheckpointRecordErasure (erase erase_scoped)
open MatrixOpeningRecordScope
noncomputable section
variable {F Factor Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory : Type}
  {b c r k n count front suffix claims m queries height leftCount size : ℕ}

def batch (raw : NativeBatchVerifier.Protocol F Input Digest Cfg Response Memory b front suffix claims m queries height) : NativeBatchVerifier.Protocol F Input Digest Cfg Response Memory b front suffix claims m queries height :=
  {raw with
    prepare := fun memory => erase (raw.prepare memory)
    respond := fun memory test => erase (raw.respond memory test)
    receiveColumns := fun memory sample => erase (raw.receiveColumns memory sample)
    choose := fun memory sample columns workers state => erase (raw.choose memory sample columns workers state)}

theorem batch_scoped (scope : Cfg → Prop)
    (raw : NativeBatchVerifier.Protocol F Input Digest Cfg Response Memory b front suffix claims m queries height) :
    BatchCallbacks scope (batch raw) :=
  ⟨fun _ => erase_scoped scope _,fun _ _ => erase_scoped scope _,fun _ _ => erase_scoped scope _,
    fun _ _ _ _ _ => erase_scoped scope _⟩

def single (raw : SingletonOpening.Protocol F Input Digest Cfg Response Memory b front suffix m queries height) : SingletonOpening.Protocol F Input Digest Cfg Response Memory b front suffix m queries height :=
  {raw with
    prepare := fun memory => erase (raw.prepare memory)
    respond := fun memory test => erase (raw.respond memory test)
    receiveColumns := fun memory sample => erase (raw.receiveColumns memory sample)
    choose := fun memory sample columns workers state => erase (raw.choose memory sample columns workers state)}

theorem single_scoped (scope : Cfg → Prop)
    (raw : SingletonOpening.Protocol F Input Digest Cfg Response Memory b front suffix m queries height) :
    BatchCallbacks scope (SingletonOpening.toBatch (single raw)) :=
  ⟨fun _ => erase_scoped scope _,fun _ _ => erase_scoped scope _,fun _ _ => erase_scoped scope _,
    fun _ _ _ _ _ => erase_scoped scope _⟩

def matrix (raw : NativeMatrixVerifier.Protocol F Factor Input Digest Cfg Response Memory leftCount b m size queries height) : NativeMatrixVerifier.Protocol F Factor Input Digest Cfg Response Memory leftCount b m size queries height :=
  {raw with
    respond := fun factor memory test => erase (raw.respond factor memory test)
    receiveColumns := fun factor memory sample => erase (raw.receiveColumns factor memory sample)
    choose := fun factor memory sample columns workers state => erase (raw.choose factor memory sample columns workers state)}

theorem matrix_scoped (scope : Cfg → Prop)
    (raw : NativeMatrixVerifier.Protocol F Factor Input Digest Cfg Response Memory leftCount b m size queries height) :
    MatrixCallbacks scope (matrix raw) :=
  ⟨fun _ _ _ => erase_scoped scope _,fun _ _ _ => erase_scoped scope _,fun _ _ _ _ _ _ => erase_scoped scope _⟩

variable [Field F]

def ntt (raw : AuthenticatedNTT.Scheme F Input Digest Cfg Response Memory CommitMemory b c r k front suffix m queries height) : AuthenticatedNTT.Scheme F Input Digest Cfg Response Memory CommitMemory b c r k front suffix m queries height :=
  {raw with
    commit := erase raw.commit
    receive := fun emission points memory => erase (raw.receive emission points memory)
    bindRows := fun emission points proposal => erase (raw.bindRows emission points proposal)
    afterQuery := fun emission packet query => erase (raw.afterQuery emission packet query)
    build := fun emission packet side => batch (raw.build emission packet side)}

theorem ntt_scoped (scope : Cfg → Prop)
    (raw : AuthenticatedNTT.Scheme F Input Digest Cfg Response Memory CommitMemory b c r k front suffix m queries height) :
    NTTRecordingScope.Callbacks scope (ntt raw) :=
  ⟨erase_scoped scope _,fun _ _ _ => erase_scoped scope _,fun _ _ _ => erase_scoped scope _,
    fun _ _ _ => erase_scoped scope _,fun _ _ _ => batch_scoped scope _⟩

def linear (raw : AuthenticatedLinear.Scheme F Input Digest Cfg Response Memory CommitMemory count b front suffix m queries height) : AuthenticatedLinear.Scheme F Input Digest Cfg Response Memory CommitMemory count b front suffix m queries height :=
  {raw with
    commit := erase raw.commit
    bindRelations := fun emission memory => erase (raw.bindRelations emission memory)
    receive := fun emission memory query => erase (raw.receive emission memory query)
    build := fun emission packet factor => single (raw.build emission packet factor)}

theorem linear_scoped (scope : Cfg → Prop)
    (raw : AuthenticatedLinear.Scheme F Input Digest Cfg Response Memory CommitMemory count b front suffix m queries height) :
    LinearRecordingScope.Callbacks scope (linear raw) :=
  ⟨erase_scoped scope _,fun _ _ => erase_scoped scope _,fun _ _ _ => erase_scoped scope _,
    fun _ _ _ => single_scoped scope _⟩

def zero (raw : AuthenticatedZeroCheck.Scheme F Factor Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory b n front suffix m queries height) : AuthenticatedZeroCheck.Scheme F Factor Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory b n front suffix m queries height :=
  {raw with
    commit := erase raw.commit
    firstRespond := fun emission points memory => erase (raw.firstRespond emission points memory)
    afterFirst := fun emission points packet coins => erase (raw.afterFirst emission points packet coins)
    send := fun emission round memory claimed => erase (raw.send emission round memory claimed)
    afterChallenge := fun emission memory challenge => erase (raw.afterChallenge emission memory challenge)
    receiveValues := fun emission subclaim memory => erase (raw.receiveValues emission subclaim memory)
    bindValues := fun emission subclaim values memory => erase (raw.bindValues emission subclaim values memory)
    build := fun emission packet => matrix (raw.build emission packet)}

theorem zero_scoped (scope : Cfg → Prop)
    (raw : AuthenticatedZeroCheck.Scheme F Factor Term FirstMessage Message Input Digest Cfg Response Memory CommitMemory b n front suffix m queries height) :
    ZeroCheckRecordingScope.Callbacks scope (zero raw) :=
  ⟨erase_scoped scope _,fun _ _ _ => erase_scoped scope _,fun _ _ _ _ => erase_scoped scope _,
    fun _ _ _ _ => erase_scoped scope _,fun _ _ _ => erase_scoped scope _,fun _ _ _ => erase_scoped scope _,
    fun _ _ _ _ => erase_scoped scope _,fun _ _ => matrix_scoped scope _⟩

end
end FormalProof4FHE.HasteBoots.PrivateHashCallbacks
