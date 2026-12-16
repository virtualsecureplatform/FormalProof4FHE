module
public import FormalProof4FHE.HasteBoots.WhirHonestWireStream

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestWireSampler
open WhirHonestWireStream (Keeps Front seq ret stop child extend)
open WhirHonestWireTrees (Good blank)
open WhirStageExecution (coefficients)
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRetry (retry Rows challenges)
open WhirLookupWeights (Table)
open WhirHonestLoop (Frames draw)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain Index)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags)
open WhirHonestGkrSweep (sweep)
open WhirHonestBranchProducer (produce)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe)
open WhirStageReader (Spec)
open WhirHonestProducerPair (generate)
noncomputable section

variable (w : World) (pr : Digest) (fuel attempts : ℕ)

section
variable {len : ℕ}


theorem retries (t : Table len) (attempts : ℕ) (pre : Input) (head : Front pre) :
    Keeps w (retry pr fuel t attempts pre) (fun x => Front x.1) := by
  induction attempts generalizing pre with
  | zero => exact stop _
  | succ n ih =>
    rw [retry]
    apply seq w (WhirHonestWireStream.draw w pr fuel _ _ head)
    intro z hz
    split
    · exact ret _ _ hz
    · exact ih _ hz

theorem tables (attempts n : ℕ) (rs : Fin n → Rows len) (pre : Input) (head : Front pre) :
    Keeps w (challenges pr fuel attempts n rs pre) (fun x => Front x.1) := by
  induction n generalizing pre with
  | zero => exact ret _ _ head
  | succ n ih =>
    rw [challenges]
    apply seq w (WhirHonestWireStream.draw w pr fuel _ _ head)
    intro y hy
    apply seq w (retries w pr fuel _ _ _ hy)
    intro z hz
    apply seq w (ih _ _ hz)
    exact fun _ h => ret _ _ h

theorem series (tag : Input) (n : ℕ) (frames : Frames n) (pre : Input) (head : Front pre) :
    Keeps w (draw pr fuel tag n frames pre) (fun t => Front t.post) := by
  induction n generalizing pre with
  | zero => exact ret _ _ head
  | succ n ih =>
    rw [draw]
    apply seq w (WhirHonestWireStream.draw w pr fuel _ _ (extend head _))
    intro x hx
    apply seq w (ih _ _ hx)
    exact fun _ h => ret _ _ h

variable {s : Setup} {n m r : ℕ} (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)

theorem layer (j : Index s) (pre : Input) (head : Front pre) :
    Keeps w (WhirHonestGkrLayer.generate pr fuel c a x f j pre) (fun t => Front t.1) := by
  unfold WhirHonestGkrLayer.generate
  apply seq w (WhirHonestWireStream.draw w pr fuel _ _ head)
  intro alpha ha
  apply seq w (series w pr fuel _ _ _ _ ha)
  intro t ht
  apply seq w (WhirHonestWireStream.draw w pr fuel _ _ (extend ht _))
  exact fun _ h => ret _ _ h

theorem layers (js : List (Index s)) (pre : Input) (head : Front pre) :
    Keeps w (sweep pr fuel a x f js c pre) (fun t => Front t.1) := by
  induction js generalizing c pre with
  | nil => exact ret _ _ head
  | cons j js ih =>
    rw [sweep]
    apply seq w (layer w pr fuel _ _ _ _ _ _ head)
    exact fun _ h => ih _ _ h

theorem gkr (pre : Input) (head : Front pre) :
    Keeps w (WhirHonestGkrSampler.generate pr fuel c a x f pre) (fun t => Front t.1) := by
  unfold WhirHonestGkrSampler.generate
  apply seq w (WhirHonestWireStream.draw w pr fuel _ _ head)
  intro first hf
  apply seq w (WhirHonestWireStream.draw w pr fuel _ _ (extend hf _))
  exact fun _ h => layers w pr fuel _ _ _ _ _ _ h

end

theorem next {A B : Type} {p : WhirForkExecution.Check A} {f : A → WhirForkExecution.Check B}
    {P : A → Prop} (ok : Keeps w p P) (rest : ∀ x, P x → Good w (f x)) :
    Good w (WhirForkExecution.next p f) :=
  (seq w (Q := fun _ => True) ok (fun x h => ⟨rest x h,fun _ _ => trivial⟩)).1

theorem both {A B : Type} {p : WhirForkExecution.Check A} {f : A → WhirForkExecution.Check B}
    (ok : Good w p) (rest : ∀ x, Good w (f x)) :
    Good w (WhirForkExecution.next p f) :=
  next w (P := fun _ => True) ⟨ok,fun _ _ => trivial⟩ (fun x _ => rest x)

section
variable {s t : Setup} {n m r : ℕ}

theorem branch (p : WhirDeltaParent.Parent) (c : Chain s n m) (a : Memory) (x : Plan s r)
    (f : Flags s) (data : WhirGkrTerminal.Data s) (msg : WhirTerminalWire.Message data) :
    Good w (produce pr fuel attempts p c a x f data msg) := by
  unfold produce
  apply both w
  · unfold WhirHonestDeltaSampler.generate
    apply next w (P := fun z => Front z.1)
    · unfold WhirHonestLookupSampler.prepare
      apply seq w (child w pr p)
      intro u hu
      apply seq w (tables w pr fuel _ _ _ _ hu)
      exact fun _ h => gkr w pr fuel _ _ _ _ _ (extend h _)
    · intro mid h
      apply next w (WhirHonestWireStream.draw w pr fuel _ _ (extend h _))
      exact fun _ _ => blank _ _
  · intro out
    apply both w (blank _ _)
    exact fun _ => blank _ _

variable {k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (a : Memory) (u : Recipe l z s t n m k) (h : Fields i k) (v : Fin 4 → Digest)
    (b : Chain s n m) (d : Chain t n m)


theorem producer : Good w (generate pr fuel attempts a u h v b d) := by
  unfold generate WhirHonestProducerPair.br WhirHonestProducerPair.ks
  apply both w (branch _ _ _ _ _ _ _ _ _ _ _)
  intro first
  apply both w (branch _ _ _ _ _ _ _ _ _ _ _)
  exact fun _ => blank _ _

end

theorem coeff (r : ℕ) (pre : Input) (head : Front pre) :
    Keeps w (coefficients pr fuel r pre) (fun t => Front t.post) := by
  induction r generalizing pre with
  | zero => exact ret _ _ head
  | succ n ih =>
    rw [coefficients]
    apply seq w (WhirHonestWireStream.draw w pr fuel _ _ head)
    intro x hx
    apply seq w (ih _ hx)
    exact fun _ h => ret _ _ h

theorem stage {p r : ℕ} (cfg : Spec p r) (a : Memory) (s : WhirHonestStageSampler.Plan cfg)
    (head : Front s.head) : Good w (WhirHonestStageSampler.generate cfg pr fuel a s) := by
  unfold WhirHonestStageSampler.generate
  apply next w (WhirHonestWireStream.draw w pr fuel _ _ (extend head _))
  intro x hx
  apply next w (WhirHonestWireStream.draw w pr fuel _ _ (extend hx _))
  intro y hy
  apply next w (coeff w pr fuel _ _ (extend hy _))
  intro z hz
  apply next w (WhirHonestWireStream.draw w pr fuel _ _ (extend hz _))
  intro f hf
  apply next w (WhirHonestWireStream.draw w pr fuel _ _ hf)
  exact fun _ _ => blank _ _

variable {s t : WhirLookupRegistration.Setup} {n m k pl pk rl rr : ℕ}
    {l : Spec pl rl} {z : Spec pk rr} (a : Memory)
    (x : WhirHonestPackageSampler.Recipe l z s t n m k)


theorem package (left : Front x.br.head) (right : Front x.ks.head) :
    Good w (WhirHonestPackageSampler.generate pr fuel a x) := by
  unfold WhirHonestPackageSampler.generate WhirHonestStagePair.both
  apply both w
  · apply both w (stage _ _ _ _ _ _ left)
    intro
    apply both w (stage _ _ _ _ _ _ right)
    exact fun _ => blank _ _
  · exact fun _ => blank _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestWireSampler
