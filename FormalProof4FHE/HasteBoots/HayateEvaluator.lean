module
public import FormalProof4FHE.HasteBoots.HayateGate

@[expose] public section
/-!
# An executable evaluator for the backward extractor

We tabulate the two halves of intermediate polynomials. Each
convolution coefficient uses one sum, with the partner coefficient
computed by subtraction modulo the polynomial degree. The single
pass over the blind rotations returns both the list of steps and
the accumulator needed for the final switch.
-/
namespace FormalProof4FHE.HasteBoots.HayateEvaluator

open NativeBlindRotation (Cipher Poly Control Controls StepTrace digit rotate)
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {q n levels dim br ks : ℕ}

/-- Keep the result of tabulation as an array. Returning a function
    here allows the compiler to move tabulation inside each read. -/
@[noinline] def tabulate {X : Type} (x : Fin n → X) : Vector X n :=
  Vector.ofFn x

def read {X : Type} (data : Vector X n) : Fin n → X := fun i => data[i]

theorem tabulate_eq {X : Type} (x : Fin n → X) : read (tabulate x) = x := by
  funext i
  simp [tabulate,read]

abbrev Stored (q n : ℕ) := Vector (ZMod q) n × Vector (ZMod q) n

def store (x : Cipher q n) : Stored q n :=
  (tabulate (x false),tabulate (x true))

def load (a : Stored q n) : Cipher q n :=
  fun half => read (if half then a.2 else a.1)

theorem store_eq (x : Cipher q n) : load (store x) = x := by
  funext b
  cases b <;> simp [store,load,tabulate_eq]

variable [NeZero n]

def convolution (x y : Poly q n) (t : Fin n) : ZMod q :=
  ∑ i : Fin n, let j := t - i
                 if i.val + j.val < n then x i * y j else -(x i * y j)

theorem convolution_eq (x y : Poly q n) :
    convolution x y = NativeBlindRotation.mul x y := by
  funext t
  unfold convolution NativeBlindRotation.mul
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (t-i)]
  · have h : (i.val + (t-i).val) % n = t.val :=
      congrArg Fin.val (add_sub_cancel i t)
    rw [ite_eq_left h]
  · intro j _ ne
    apply ite_eq_right
    intro eq
    have e : i+j=t := Fin.ext eq
    exact ne (by rw [← e,add_sub_cancel_left])
  simp

def external (bits : ℕ) (key : Control q n levels) (x : Cipher q n) : Stored q n :=
  let d := fun b => tabulate (fun i : Fin levels => tabulate (digit bits i (x b)))
  let low := d false
  let high := d true
  store (fun b t => ∑ a : Bool, ∑ i : Fin levels,
    convolution (read (read (if a then high else low) i)) (key a i b) t)

theorem external_eq (bits : ℕ) (key : Control q n levels) (x : Cipher q n) :
    load (external bits key x) = NativeBlindRotation.externalProduct bits key x := by
  simp only [external,store_eq,convolution_eq]
  funext b t
  apply Finset.sum_congr rfl
  intro a _
  cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true,tabulate_eq]

def record (bits : ℕ) (key : Control q n levels) (j : ℕ) (acc : Cipher q n) :
    StepTrace q n :=
  let r := store (fun b => rotate j (acc b))
  let d := store (load r - acc)
  let e := external bits key (load d)
  let out := store (acc + load e)
  ⟨load r,load d,load e,load out⟩

theorem record_eq (bits : ℕ) (key : Control q n levels) (j : ℕ) (acc : Cipher q n) :
    record bits key j acc = NativeBlindRotation.makeStep bits key j acc := by
  simp only [record,store_eq,external_eq,NativeBlindRotation.makeStep]

def blind (bits : ℕ) : Controls q n levels → Cipher q n → List (StepTrace q n) × Cipher q n
  | [], acc => ([],acc)
  | (key,j) :: rest, acc =>
    let s := record bits key j acc
    let r := blind bits rest s.output
    (s :: r.1,r.2)

theorem blind_eq (bits : ℕ) (cs : Controls q n levels) (acc : Cipher q n) :
    blind bits cs acc =
      (NativeBlindRotation.makeTrace bits cs acc,NativeBlindRotation.run bits cs acc) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    cases c
    rw [blind,ih,record_eq]
    rfl

def switch (bits : ℕ) (key : NativeKeySwitch.Key q n levels) (acc : Cipher q n) :
    CanonicalKeySwitch.Trace q n :=
  let d := tabulate (fun i : Fin levels => tabulate (digit bits i (-acc false)))
  let e := store (fun b t => ∑ i : Fin levels, convolution (read (read d i)) (key i b) t)
  let y := store (NativeKeySwitch.initial acc + load e)
  ⟨load e,load y⟩

theorem switch_eq (bits : ℕ) (key : NativeKeySwitch.Key q n levels) (acc : Cipher q n) :
    switch bits key acc = CanonicalKeySwitch.makeTrace bits key acc := by
  simp only [switch,store_eq,tabulate_eq,convolution_eq]
  rfl

variable (bb sb stride : ℕ) (key : NativePBS.PublicKey q n dim br ks)
    (x : NativePBS.Inputs q dim)

def trace : CanonicalPBS.Trace q n :=
  let front := NativePublic.frontend (n := n) stride x.1 x.2
  let r := blind bb (NativePBS.controls key front) (load (store (NativePBS.initial front)))
  ⟨r.1,r.2,switch sb key.switching (NativePBS.bias r.2)⟩

theorem trace_eq : trace bb sb stride key x = CanonicalPBS.makeTrace bb sb stride key x := by
  simp only [trace,store_eq,blind_eq,switch_eq,CanonicalPBS.makeTrace]

theorem valid (shape : dim ≤ n) :
    let t := trace bb sb stride key x
    CanonicalPBS.Relation bb sb stride shape key x
      (NativeKeySwitch.extract shape t.finalStage.switched) t := by
  rw [trace_eq]
  exact CanonicalPBS.makeTrace_valid _ _ _ _ _ _

end FormalProof4FHE.HasteBoots.HayateEvaluator
