module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceDraws

@[expose] public section
/-! Every deferred challenge address is a prefix of the growing transcript. A single bound on the final child input covers all those addresses, including gamma and rho. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open HayateRustRun (Effects)
open HayateRustTokens (Token)
open HayateFlow (identity receipt)
open HayateFieldRequest (address)
open HayateDomains (challenge framed)
open HayateHistory (frames)
open HayateCallList (effective)
open HayateConsistency (Log)
open NativeTranscript (Transcript utf8 requestInput absorb)
open TranscriptFrame (Frame lengthLimit littleEndian)
open Wire (Bytes)
open InputIndexedOracle (World)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 28000
set_option exponentiation.threshold 1024
variable {α S X : Type} {m : Model α} {fx : Effects α S} {out : Emission α S}
    {w : World} {s : Transcript} {x y z : HayateFlow.Cursor}
    {t : Token} {ts : List Token} {xs ys here : List Bytes}
    {enc : X ↪ Bytes} {log : Log X} {name body : Bytes} {n : ℕ}
open HayateLeaves (Sextic)
open NativeRootMessage (Digest)
open NativeFieldVector (State)
open NativeBatch (sample resumeAt Path)
open ByteOracle.Xof.Deferred.Packed.Adaptive
open HayateRustBatch (channel)
open HayateRustChannel (offered)
variable {L r i : ℕ} {p : HayateReadRows.Plan r} {u : NativeBatch.Input p}
    {pf : Vectors.Proof} {dest parent : Transcript} {replies : List HayateRustChannel.Reader}
    {polys : List (Sextic × Sextic)} {vals : List Sextic} {z' : State} {label : String}

namespace Growth

theorem asked (s : Transcript) (label : String) :
    s.input.length ≤ (NativeBatch.address s label).length := by
  rw [NativeBatch.address,HayateTypedInput.encoded,List.length_append]
  omega

theorem replied (h : sample w s label = some z') :
    (NativeBatch.address s label).length ≤ (resumeAt w z').input.length := by
  rw [resumeAt,HayateRustFrames.received _ h]
  change (address (HayateTypedInput.prepare s .extension) (utf8 label) 6).length ≤ _
  simp only [address,absorb,List.length_append]
  omega

theorem rounds (h : HayateRustBatch.Batch w i s polys vals dest replies) :
    s.input.length ≤ dest.input.length ∧
      ∀ q ∈ replies, q.1.length ≤ dest.input.length := by
  induction h with
  | nil => exact ⟨le_rfl,by simp⟩
  | @cons i s ps vs dst calls q z read _ ih =>
    have size := (replied (s := offered s channel i q) (label := channel.alpha) read).trans ih.1
    have init : s.input.length ≤ (offered s channel i q).input.length := by
      simp only [offered,NativeTranscript.appendBytes,absorb,List.length_append]
      omega
    refine ⟨init.trans ((asked _ _).trans size),?_⟩
    intro pair mem
    rcases List.mem_cons.mp mem with rfl | past
    · exact size
    exact ih.2 _ past

theorem before (path : Path w u pf parent) :
    ∀ q ∈ path.requests, q.1.length ≤ path.beforeSeed.input.length := by
  obtain ⟨first,rest⟩ := rounds path.rounds
  have rho := (replied path.rs).trans first
  have gamma := (replied path.gs).trans ((asked _ _).trans rho)
  intro pair mem
  simp only [Path.requests,List.mem_cons] at mem
  rcases mem with rfl | rfl | later
  · exact gamma
  · exact rho
  exact rest _ later

theorem closing (path : Path w u pf parent) (result : Digest) :
    path.beforeSeed.input.length ≤ (path.finishKey result).length := by
  refine le_trans ?_ (ByteOracle.Xof.Deferred.Packed.Adaptive.size path result)
  simp only [Path.key,NativeBatch.Link.input,NativeBatch.Link.prior,
    NativeTranscript.appendBytes,requestInput,absorb,List.length_append]
  omega

theorem fits_all (path : Path w u pf parent) {result : Digest}
    (last : fits L (path.finishKey result)) :
    ∀ q ∈ path.requests, fits L q.1 :=
  fun q mem => (before path q mem).trans ((closing path result).trans last)

theorem metadata (path : Path w u pf parent) {result : Digest}
    (limit : 2^27+L < lengthLimit) (fork : fits L (Path.forkKey u parent).input)
    (last : fits L (path.finishKey result)) :
    NativeBatch.Fits u pf :=
  path.fits (fork.trans_lt limit)
    ((fits_all path last path.gammaCall List.mem_cons_self).trans_lt limit)

theorem labels (path : Path w u pf parent) {result : Digest}
    (limit : 2^27+L < lengthLimit) (fork : fits L (Path.forkKey u parent).input)
    (last : fits L (path.finishKey result)) :
    ∀ x ∈ path.requests.map Prod.fst, ∃ i, ByteOracle.outer L i = x := by
  intro x mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,atIndex⟩ := List.mem_iff_getElem?.mp hq
  have framed := ((path.via (metadata path limit fork last)).current j q atIndex).framed
  exact (ByteOracle.on_outer _).mpr ⟨fits_all path last _ hq,framed⟩

end Growth

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
