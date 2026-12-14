module
public import FormalProof4FHE.HasteBoots.WhirDeltaGroups
public import FormalProof4FHE.HasteBoots.NativeForkAncestry
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDeltaParent
open InputIndexedOracle NativeTranscript
open NativeUsizeMessage (Usize)
open NativePrefixCodec (usize product)
open NativeRootMessage (Digest)
open NativeForkAncestry (seedInput seedFrames seedInput_parsed identity_header)
open NativeChildSeedView (seededFrames HasHeader)
open TranscriptFrame (Frame Valid encodeMany)
open WhirSharedMachine (shared history seen exposed)
open WhirMerkleCache (cache cache_eq)
open WhirStoppedCache (frozenCache)
open WhirSeedOrder (Ordered recover risk)
open NativeFields (goldilocksModulus)
open scoped Classical
noncomputable section


def auxTag := utf8 "HasteBoots Protocol-14 HVZK aux_mask root v1"
def multTag := utf8 "committed-rhs zk gkr mult commitment v1"
def emptyTag := utf8 "extension lookup multiplicities"
def label := utf8 "classical extension lookup child v1"
def context := utf8 "packed extension tuple lookup"
def deltaTag := utf8 "LogUp-GKR hvzk committed mult batch delta"

def codec := product usize NativeByteCodec.digest
def upfront (m : Usize) (root : Digest) : Frame := ⟨1,auxTag,codec.encode (m,root)⟩
def commitment (root : Digest) : Frame := ⟨1,multTag,List.ofFn root⟩
def empty : Frame := ⟨1,emptyTag,NativeUsizeMessage.encode 0⟩

structure Parent where
  early : List Frame
  m : Usize
  aux : Digest
  between : List Frame
  mult : Digest
  validEarly : ∀ f ∈ early, Valid f
  validBetween : ∀ f ∈ between, Valid f

variable (pr : Digest) (p : Parent)
def frames := (p.early ++ upfront p.m p.aux :: p.between) ++ [commitment p.mult,empty]
def parent : Transcript := ⟨encodeMany (frames p),pr⟩
def key := seedInput (parent pr p) label context

theorem valid : ∀ f ∈ frames p, Valid f := by
  intro f hf
  simp only [frames,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with (h|rfl|h)|rfl|rfl
  · exact p.validEarly f h
  · refine ⟨by change auxTag.length < _; decide +kernel,?_⟩
    change (codec.encode (p.m,p.aux)).length < _
    simp only [codec,product,usize,NativeByteCodec.digest_encode,List.length_append,List.length_ofFn]
    have h := NativeUsizeMessage.encode_length p.m
    unfold TranscriptFrame.lengthLimit
    omega
  · exact p.validBetween f h
  · exact ⟨by change multTag.length < _; decide +kernel,by
      change (List.ofFn p.mult).length < _
      rw [List.length_ofFn]
      decide +kernel⟩
  · exact ⟨by decide +kernel,by decide +kernel⟩

theorem parsed : NativeParentInputView.parseParent (key pr p) =
    some (seedFrames (frames p) label context) :=
  seedInput_parsed _ _ _ _ rfl (valid p) (by decide +kernel) (by decide +kernel)

theorem unique {a b : Parent} (len : a.early.length = b.early.length)
    (eq : key pr a = key pr b) : a = b := by
  have h := congrArg NativeParentInputView.parseParent eq
  rw [parsed,parsed] at h
  unfold seedFrames at h
  have e := List.append_cancel_right (Option.some.inj h)
  unfold frames at e
  obtain ⟨body,last⟩ := List.append_inj e (by
    have l := congrArg List.length e
    simp only [List.length_append,List.length_cons,List.length_nil] at l ⊢
    omega)
  obtain ⟨early,rest⟩ := List.append_inj body len
  obtain ⟨head,between⟩ := List.cons.inj rest
  have pair : (a.m,a.aux) = (b.m,b.aux) := codec.encode_injective (congrArg Frame.message head)
  obtain ⟨size,aux⟩ := Prod.mk.inj pair
  have mult : a.mult = b.mult := List.ofFn_injective (congrArg Frame.message (List.cons.inj last).1)
  cases a
  cases b
  congr 1

def fallback : Parent := ⟨[],0,default,[],default,by simp,by simp⟩
def decode (index : ℕ) (x : Input) : Parent :=
  if h : ∃ a : Parent, a.early.length = index ∧ key pr a = x then h.choose else fallback

theorem decoded : decode pr p.early.length (key pr p) = p := by
  have h : ∃ a : Parent, a.early.length = p.early.length ∧ key pr a = key pr p := ⟨p,rfl,rfl⟩
  rw [decode,dite_eq_left h]
  exact unique pr h.choose_spec.1 h.choose_spec.2

def header (d : Digest) := encodeMany (seededFrames pr label context d)
def read (x : Input) : Digest :=
  (NativeChildSeedView.quote (x.take (header pr (fun _ => 0)).length)).getD (fun _ => 0)

theorem quoted (d : Digest) (extra : Input) : read pr (header pr d ++ extra) = d := by
  have size : (header pr (fun _ => 0)).length = (header pr d).length := by
    simp only [header,seededFrames,encodeMany,List.length_append,TranscriptFrame.encode_length,
      List.length_ofFn]
  have h := NativeChildSeedView.quote_complete pr label context d [] (by
    rw [List.append_nil]
    exact NativeChildSeedView.seededFrames_valid pr label context d (by decide +kernel) (by decide +kernel))
  rw [List.append_nil] at h
  rw [read,size,List.take_left,header,h,Option.getD_some]

def fork := TypedTranscriptChild.forkCore goldilocksModulus 4 7 (parent pr p) label context

variable (u : World)
def child := (TypedTranscriptChild.identityExecute goldilocksModulus 4 7 (shared u)
  (forkChild (shared u) (parent pr p) label context).run.1.2).1

theorem actual :
    (OracleProgram.run (fork pr p) (shared u)).run.1.2.bytes = some (child pr p u) := by
  rw [fork,TypedTranscriptChild.run_forkCore]
  rfl

theorem child_header :
    ∃ rest, (child pr p u).input = header pr (block u (key pr p) 0 64) ++ rest := by
  have h := NativeChildSeedView.forkChild_header (shared u) (parent pr p) label context
    (by decide +kernel) (by decide +kernel)
  obtain ⟨tail,_,eq⟩ := identity_header goldilocksModulus 4 7 _ _ _ _ _ _ h (by decide +kernel)
  rw [WhirAuxFork.concat] at eq
  exact ⟨_,eq⟩

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

def Observed :=
  (OracleProgram.run (fork pr p) (shared u)).run.2.Sublist (history step q start u).2

theorem cached (obs : Observed pr p u step start q) :
    cache step start q u (key pr p) = some (block u (key pr p) 0 64) := by
  rw [cache_eq]
  refine ⟨List.any_eq_true.mpr ⟨.output (key pr p) 0 (bytes (shared u) (key pr p) 0 64),
    obs.subset ?_,?_⟩,rfl⟩
  · rw [fork,TypedTranscriptChild.run_forkCore]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · simp only [exposed,bytes,List.length_ofFn,decide_eq_true_eq]
    exact ⟨trivial,by decide⟩

open WhirRowSearch (streamKey)
def lookup (index : ℕ) (old : WhirMultiProof.Cache) (xs : Input) :=
  decode pr index (recover old (read pr xs))


theorem bind_parent (ord : Ordered step start q (read pr) u)
    (obs : Observed pr p u step start q) {pre post : Input} {z : WhirGoldFour.K}
    (pref : (child pr p u).input <+: pre)
    (done : WhirGamma.completed pr deltaTag pre post z (shared u) (history step q start u).2) :
    lookup pr p.early.length (WhirCacheAgreement.oldAt step start q pr deltaTag pre u) pre = p := by
  obtain ⟨more,rfl⟩ := pref
  let pre := (child pr p u).input ++ more
  let x := streamKey pr deltaTag pre
  have atPre (ys : Input) : read pr ((child pr p u).input ++ ys) = block u (key pr p) 0 64 := by
    obtain ⟨rest,h⟩ := child_header pr p u
    rw [h,List.append_assoc,quoted]
  have atKey : read pr x = block u (key pr p) 0 64 := by
    unfold x pre
    rw [WhirAuxFork.prefix_key,List.append_assoc,atPre]
  have h := cached pr p u step start q obs
  rw [← atKey] at h
  have found := (ord x _ (WhirGamma.completed_observed step start pr q done).1 h).2
  change lookup pr p.early.length (frozenCache step start q x u) pre = p
  rw [lookup,show read pr pre = read pr x from (atPre more).trans atKey.symm,found,decoded]

end
end FormalProof4FHE.HasteBoots.WhirDeltaParent
