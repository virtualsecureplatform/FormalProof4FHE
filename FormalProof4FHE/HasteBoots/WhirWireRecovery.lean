module
public import FormalProof4FHE.HasteBoots.WhirProofBytes

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirWireRecovery
open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open WhirProofBytes (Fields Ext Vec Path codec install proof groups opening)
open WhirProofRounds (Opening)
open WhirForkVerifier (Wire)
open WhirProofLoop (Proof)

variable {k : ℕ}

def ExtFits {j : ℕ} (op : Opening j) :=
  op.blocks.length < 2^64 ∧ op.path.length < 2^64

structure Fits (p : Proof) : Prop where
  rows : ∀ i, (p.firstPath.rows i).length < 2^64
  masks : p.firstPath.masks.length < 2^64
  paths : p.firstPath.paths.length < 2^64
  siblings : ∀ l ∈ p.firstPath.paths, l.length < 2^64
  maskPath : p.firstPath.maskPath.length < 2^64
  second : ExtFits p.secondPath
  third : ExtFits p.thirdPath
  last : ExtFits p.final.opening

def paths (l : List (List Digest)) (count : l.length < 2^64)
    (size : ∀ x ∈ l, x.length < 2^64) : Vec Path :=
  ⟨l.attach.map (fun x => ⟨x.val,size _ x.property⟩),by simpa⟩

theorem paths_out (l : List (List Digest)) (count size) :
    (paths l count size).val.map Subtype.val = l := by
  simp [paths,Function.comp_def]

theorem paths_in (l : Vec Path) (count size) :
    paths (l.val.map Subtype.val) count size = l := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp [paths]
  · intro i _ _
    apply Subtype.ext
    simp [paths]

def ext {j : ℕ} (op : Opening j) (h : ExtFits op) : Ext j :=
  (⟨op.blocks,h.1⟩,⟨op.path,h.2⟩)

def extract (w : Wire k) (h : Fits w.proof) : Fields :=
  let p := w.proof
  let b := p.firstPath
  let x := p.initial.msg
  let y := p.second.msg
  let z := p.third.msg
  ((fun i => (w.groups i).tree,fun i => (w.groups i).slot,fun i => (w.groups i).count),
   (w.root,w.mask,⟨b.masks,h.masks⟩,⟨b.maskPath,h.maskPath⟩),
   p.initial.checks,
   (fun i => ⟨b.rows i,h.rows i⟩,paths b.paths h.paths h.siblings),
   ((x.nextRoot,x.ood,p.second.checks,x.nonce),
    (y.nextRoot,y.ood,ext p.secondPath h.second,p.third.checks,y.nonce),
    (z.nextRoot,z.ood,ext p.thirdPath h.third,p.terminal,z.nonce)),
   (p.final.poly,ext p.final.opening h.last,p.final.nonce))

theorem fits (a : Fields) : Fits (proof a) := by
  rcases a with ⟨md,m,initial,cols,⟨x,y,z⟩,last⟩
  refine ⟨fun i => (cols.1 i).property,m.2.2.1.property,?_,?_,m.2.2.2.property,
    ⟨y.2.2.1.1.property,y.2.2.1.2.property⟩,
    ⟨z.2.2.1.1.property,z.2.2.1.2.property⟩,
    ⟨last.2.1.1.property,last.2.1.2.property⟩⟩
  · simpa only [proof,List.length_map] using cols.2.property
  · intro l hl
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    exact v.property

theorem recover (w : Wire k) (h : Fits w.proof) : install w (extract w h) = w := by
  simp only [install,extract,proof,opening,ext,paths_out]
  rfl

theorem inverse (w : Wire k) (a : Fields) :
    extract (install w a) (fits a) = a := by
  simp only [extract,install,groups,proof,opening,ext,paths_in]

theorem injective (w : Wire k) : Function.Injective (install w) := by
  intro a b eq
  have same (u v : Wire k) (hu : Fits u.proof) (hv : Fits v.proof) (h : u = v) :
      extract u hu = extract v hv := by subst v; rfl
  have h := same _ _ (fits a) (fits b) eq
  rwa [inverse,inverse] at h

def read (w : Wire k) (bytes : Input) :=
  (NativeExactCodec.read codec bytes).map (install w)

theorem roundtrip (w : Wire k) (h : Fits w.proof) :
    read w (codec.encode (extract w h)) = some w := by
  rw [read,NativeExactCodec.read_encode,Option.map_some,recover]

theorem canonical {w v : Wire k} {bytes : Input} (h : read w bytes = some v) :
    ∃ hv : Fits v.proof, codec.encode (extract v hv) = bytes := by
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨fits a,(congrArg codec.encode (inverse w a)).trans
    (NativeExactCodec.read_sound _ _ _ ha)⟩

theorem unique {w v : Wire k} {xs ys : Input}
    (hx : read w xs = some v) (hy : read w ys = some v) : xs = ys := by
  obtain ⟨_,ex⟩ := canonical hx
  obtain ⟨_,ey⟩ := canonical hy
  exact ex.symm.trans ey

end FormalProof4FHE.HasteBoots.WhirWireRecovery
