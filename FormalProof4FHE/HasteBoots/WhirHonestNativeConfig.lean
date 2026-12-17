module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeStage
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRun

@[expose] public section
/-! Configure the public case from lookup data, stage registrations and the public transcript context. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeConfig
open NativeRootMessage (Digest)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeAllocation (equations gates)
open WhirHonestNativeJob (plan job space)
open WhirHonestNativeStage (Stage init bank seed)
open WhirHonestNativeSeed (Recipe)
open WhirHonestCommitPlan (Fields write)
open WhirHonestEncodedRecipe (recipe)
open WhirGkrTerminal (Data)
open WhirLogSelection (Case)
open WhirTableInput (Side)
open WhirMainStages (Machine)
open WhirOtp (Memory)
noncomputable section

structure Context where
  profile : Digest
  aux : Digest
  lc : Digest
  rc : Digest
  pow18 : Bool
  budget : ℕ
  index : ℕ
  fields : Fields index 11
  first : Machine 11 budget
  second : Machine 11 budget
  left : Side 41
  right : Side 25

variable (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (x : Data (br b)) (y : Data (ks z))
    (l : Stage (plan x y).left x 186) (r : Stage (plan x y).right y 25)
    (memory first second : Memory)

def config : Case where
  pl := x.shape.extra
  pk := y.shape.extra
  rl := 186
  rr := 25
  l := WhirHonestEncodedReader.spec l.cfg (bank l)
  z := WhirHonestEncodedReader.spec r.cfg (bank r)
  pow18 := c.pow18
  d := c.profile
  k := 11
  nz := by infer_instance
  budget := c.budget
  fuel := 9
  attempts := 1
  br := br b
  ks := ks z
  index := c.index
  mode := write c.profile 9 memory (recipe (seed x y l r first second))
    c.fields (fun _ => 0)
  n := equations
  m := gates
  reg := ⟨fun _ => init x y l r,
    fun _ => (init x y l r).left.payload,
    fun _ => (init x y l r).right.payload⟩
  ctx := c.aux
  gl := 41
  gr := 25
  left := c.left
  right := c.right
  x := c.first
  y := c.second
  lc := c.lc
  rc := c.rc
  joint := true

def build : Recipe where
  c := config c x y l r memory first second
  b := b
  d := z
  left := rfl
  right := rfl
  dim := rfl
  budget := rfl
  gates := rfl
  fuel := rfl
  attempts := rfl
  rl := rfl
  rr := rfl
  gl := rfl
  gr := rfl
  aux := memory
  first := bank l
  second := bank r
  seed := seed x y l r first second
  fields := c.fields
  route := WhirHonestNativeStage.checked x y l r
  blank := fun _ => rfl
  last := WhirHonestNativeJob.last x y

theorem calibrated : (build c x y l r memory first second).c.k = 11 ∧ (build c x y l r memory first second).c.m + 1 = 1745 ∧
    (build c x y l r memory first second).c.n = 2^22 ∧ (build c x y l r memory first second).c.pow18 = c.pow18 :=
  ⟨rfl,rfl,rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeConfig
