module
public import FormalProof4FHE.HasteBoots.WhirGateWire

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirGateLoop
open WhirGoldFour (K)
open WhirGateWire WhirGateTransfer WhirGateReplay WhirGateLayout WhirGateSteps
open WhirGamma WhirSharedMachine WhirRowReplay WhirPriorScalars
open WhirAuxBatch (linTag)
open WhirMultiProof (Quartic extValue)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript
noncomputable section

variable {k r n m : ℕ} {profile : Digest} {u : World} {log : List Observation}

theorem receipt {tag pre post : Input} {x : K}
    (done : completed profile tag pre post x (shared u) log) :
    post.length = pre.length + stride profile tag ∧ pre <+: post := by
  obtain ⟨_,_,hd,_⟩ := done
  obtain ⟨len,eq⟩ := extension profile tag hd
  exact ⟨len,List.prefix_iff_eq_take.mpr eq.symm⟩

theorem stride_pos (pr : Digest) (tag : Input) : 0 < stride pr tag := by
  unfold stride
  omega

def Loop (pr : Digest) (w : World) (obs : List Observation) (tag : Input)
    (states : ℕ → Input) (extra : Fin k → Input) (xs : Fin k → K) :=
  ∀ i, completed pr tag (states i.val ++ extra i) (states (i.val+1)) (xs i) (shared w) obs

variable {states : ℕ → Input} {tag : Input} {extra : Fin k → Input} {xs : Fin k → K}

theorem order (run : Loop profile u log tag states extra xs) {j l : ℕ} (le : j ≤ l) (lim : l ≤ k) :
    states j <+: states l := by
  induction l,le using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ l _ ih =>
    have step := (receipt (run ⟨l,lim⟩)).2
    exact (ih (by omega)).trans ((List.prefix_append _ _).trans step)

theorem lengths (run : Loop profile u log tag states extra xs) {w : ℕ}
    (fixed : ∀ i, (extra i).length = w) (l : ℕ) (lim : l ≤ k) :
    (states l).length = (states 0).length + l * (w + stride profile tag) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have step := (receipt (run ⟨l,lim⟩)).1
    rw [List.length_append,fixed] at step
    change (states (l+1)).length = (states l).length + w + _ at step
    rw [step,ih (by omega),Nat.succ_mul]
    omega

theorem contained (run : Loop profile u log tag states extra xs) (i : Fin k)
    {whole : Input} (top : states k <+: whole) :
    states i.val ++ extra i <+: whole :=
  (receipt (run i)).2.trans ((order run i.isLt le_rfl).trans top)

def startR (pr : Digest) (L : ℕ) := L + stride pr linTag + ySize
def atR (pr : Digest) (L j : ℕ) := startR pr L + j * stride pr rTag
def startZ (pr : Digest) (L count : ℕ) := atR pr L count + stride pr rhoTag
def delta (pr : Digest) := polySize + stride pr zTag
def atZ (pr : Digest) (L count j : ℕ) := startZ pr L count + j * delta pr + polySize

theorem r_step (pr : Digest) (L : ℕ) {j l : ℕ} (lt : j < l) :
    atR pr L j + stride pr rTag ≤ atR pr L l := by
  unfold atR
  rw [add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _

theorem z_step (pr : Digest) (L : ℕ) {j l : ℕ} (lt : j < l) :
    atZ pr L k j + stride pr zTag ≤ atZ pr L k l := by
  have h := Nat.mul_le_mul_right (delta pr) (show j+1 ≤ l from lt)
  rw [Nat.succ_mul] at h
  unfold atZ
  have h' : j * delta pr + (polySize + stride pr zTag) ≤ l * delta pr := h
  omega

def index (pr : Digest) (L : ℕ) (k : ℕ) [NeZero k] (len : ℕ) : Fin k :=
  if len < atR pr L k then Fin.ofNat k ((len-startR pr L) / stride pr rTag)
  else Fin.ofNat k ((len-(startZ pr L k + polySize)) / delta pr)

theorem index_r (pr : Digest) (L : ℕ) [NeZero k] (i : Fin k) :
    index pr L k (atR pr L i.val) = i := by
  have h := r_step pr L i.isLt
  have pos := stride_pos pr rTag
  rw [index,ite_eq_left (by omega),atR,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ pos]
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem index_z (pr : Digest) (L : ℕ) [NeZero k] (i : Fin k) :
    index pr L k (atZ pr L k i.val) = i := by
  have le : atR pr L k ≤ atZ pr L k i.val := by unfold atZ startZ; omega
  have pos : 0 < delta pr := Nat.add_pos_right _ (stride_pos pr zTag)
  have eq : atZ pr L k i.val - (startZ pr L k + polySize) = i.val * delta pr := by
    unfold atZ
    omega
  rw [index,ite_eq_right (Nat.not_lt.mpr le),eq,Nat.mul_div_cancel _ pos]
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

structure Batch (k : ℕ) where
  y : Quartic
  polys : Fin k → Four
  sent : Four
  rs : Fin k → K
  rho : K
  zs : Fin k → K

variable (b : Batch k)

def poly (i : Fin k) := values (b.polys i)
def frames (i : Fin k) := polyFrame i.val (b.polys i)

def claim [NeZero k] : ℕ → K
  | 0 => boolean (poly b 0)
  | j+1 => horner (poly b (Fin.ofNat k j)) (b.zs (Fin.ofNat k j))

def result [NeZero k] : Round k :=
  ⟨extValue b.y,values b.sent,claim b 0,claim b k,b.rho,b.rs,b.zs⟩

def Checks [NeZero k] := b.rho ≠ 0 ∧ ∀ i, boolean (poly b i) = claim b i.val

theorem recurrence [NeZero k] (ok : Checks b) : Recurrence (result b) (poly b) (claim b) := by
  refine ⟨rfl,fun j => (ok.2 j).symm,?_,rfl⟩
  intro j
  have h : Fin.ofNat k j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [claim,h]
  rfl

/-- Transcript states at loop boundaries. The cubic is absorbed before the z draw. -/
structure Run (pr : Digest) (w : World) (obs : List Observation) (pre last : Input) where
  r : ℕ → Input
  z : ℕ → Input
  initial : r 0 = pre ++ yFrame b.y
  first : Loop pr w obs rTag r (fun _ => []) b.rs
  scale : completed pr rhoTag (r k) (z 0) b.rho (shared w) obs
  second : Loop pr w obs zTag z (frames b) b.zs
  finish : last = z k ++ endFrame b.sent

variable {pre last : Input} {L : ℕ} (run : Run b profile u log pre last)

include run in
theorem r_len (size : pre.length = L + stride profile linTag) (j : ℕ) (lim : j ≤ k) :
    (run.r j).length = atR profile L j := by
  rw [lengths run.first (w := 0) (fun _ => rfl) j lim,run.initial,List.length_append,
    (sizes 0 (by decide) b.y b.sent).1,size,zero_add]
  rfl

include run in
theorem z_len (size : pre.length = L + stride profile linTag) (bound : k ≤ 12)
    (j : ℕ) (lim : j ≤ k) :
    (run.z j).length = startZ profile L k + j * delta profile := by
  have fixed (i : Fin k) : (frames b i).length = polySize :=
    (sizes i.val (i.isLt.trans_le bound) b.y (b.polys i)).2.1
  rw [lengths run.second fixed j lim,(receipt run.scale).1,r_len b run size k le_rfl]
  rfl

include run in
theorem last_len (size : pre.length = L + stride profile linTag) (bound : k ≤ 12) :
    last.length = startZ profile L k + k * delta profile + endSize := by
  rw [run.finish,List.length_append,z_len b run size bound k le_rfl,
    (sizes 0 (by decide) b.y b.sent).2.2]

theorem truncate_at {a all : Input} {len : ℕ} (h : a <+: all) (sz : a.length = len) :
    all.take len = a := by rw [← sz,← List.prefix_iff_eq_take.mp h]

include run in
theorem z_in : run.z k <+: last := by
  exact ⟨endFrame b.sent,run.finish.symm⟩

include run in
theorem r_in : run.r k <+: last :=
  (receipt run.scale).2.trans ((order run.second (Nat.zero_le k) le_rfl).trans (z_in b run))

include run in
theorem decode_y (size : pre.length = L + stride profile linTag) :
    readScalar (tailBytes 33 (last.take (startR profile L))) = b.y := by
  have h := (order run.first (Nat.zero_le k) le_rfl).trans (r_in b run)
  have sz := r_len b run size 0 (Nat.zero_le _)
  rw [atR,zero_mul,add_zero] at sz
  rw [truncate_at h sz,run.initial,read_y]

include run in
theorem z_pre (size : pre.length = L + stride profile linTag) (bound : k ≤ 12) (i : Fin k) :
    (run.z i.val ++ frames b i).length = atZ profile L k i.val := by
  rw [List.length_append,z_len b run size bound _ i.isLt.le,frames,
    (sizes _ (i.isLt.trans_le bound) b.y (b.polys i)).2.1]
  rfl

include run in
theorem decode_poly (size : pre.length = L + stride profile linTag) (bound : k ≤ 12)
    (i : Fin k) : message (last.take (atZ profile L k i.val)) = poly b i := by
  rw [truncate_at (contained run.second i (z_in b run)) (z_pre b run size bound i),frames,read_poly]
  rfl

def Recorded (pr : Digest) (w : World) (obs : List Observation) (all : Input)
    (label : Input) (pos : ℕ) (x : K) :=
  pos + stride pr label ≤ all.length ∧
    ∃ post, completed pr label (all.take pos) post x (shared w) obs

theorem record {all post : Input} {pos : ℕ} {x : K}
    (done : completed profile tag pre post x (shared u) log)
    (sz : pre.length = pos) (top : post <+: all) :
    Recorded profile u log all tag pos x := by
  obtain ⟨len,sub⟩ := receipt done
  rw [Recorded,truncate_at (sub.trans top) sz,← sz,← len]
  exact ⟨top.length_le,post,done⟩

include run in
theorem reads {all : Input} (top : last <+: all) (size : pre.length = L + stride profile linTag)
    (bound : k ≤ 12) :
    (∀ i, Recorded profile u log all rTag (atR profile L i.val) (b.rs i)) ∧
    Recorded profile u log all rhoTag (atR profile L k) b.rho ∧
    (∀ i, Recorded profile u log all zTag (atZ profile L k i.val) (b.zs i)) := by
  refine ⟨fun i => record (run.first i) ?_ ?_,record run.scale (r_len b run size k le_rfl) ?_,
    fun i => record (run.second i) (z_pre b run size bound i) ?_⟩
  · rw [List.append_nil,r_len b run size _ i.isLt.le]
  · exact (order run.first i.isLt le_rfl).trans ((r_in b run).trans top)
  · exact (order run.second (Nat.zero_le k) le_rfl).trans ((z_in b run).trans top)
  · exact (order run.second i.isLt le_rfl).trans ((z_in b run).trans top)

end
end FormalProof4FHE.HasteBoots.WhirGateLoop
