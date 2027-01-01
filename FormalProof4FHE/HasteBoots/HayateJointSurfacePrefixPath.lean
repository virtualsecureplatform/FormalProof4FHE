module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesTurns

@[expose] public section
/-! Establish exact query sequences for the adaptive Rust transcript reader. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

open Filter
open HayateWide (Reads)
open Wire (Bytes)
open ByteOracle (Address)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed (RawStream)
open ByteOracle.Xof.Deferred.Packed
open ByteOracle.Xof.Deferred.Packed.Adaptive
open Submission (full)
namespace Caller.Capped
open MachineCode.Queries (visited visited_bind visited_length)
variable {α T X Y : Type} {w : World} {n d L : ℕ} {x : X} {y : Y}
    {xs ys zs : List Bytes} {p : Program L X} {q : Program L (Option X)}
def requests (p : Program L X) (w : World) (d : ℕ) :=
  visited (table L w) (ByteOracle.bytes L) (p.eval w d)

/-- Eventually the entire ordered list of consulted byte inputs, including
repeated inputs and field receipts, agrees with the operational trace. -/
def Path (p : Program L X) (w : World) (x : X) (xs : List Bytes) :=
  ∀ᶠ d in atTop, (p.eval w d).result (table L w) = x ∧ requests p w d = xs

theorem Path.done (x : X) : Path (Program.done (L := L) x) w x [] :=
  Eventually.of_forall fun _ => ⟨rfl,rfl⟩

theorem Path.gives (path : Path p w x xs) : p.Gives w x xs.length := by
  filter_upwards [path] with d step
  refine ⟨step.1,?_⟩
  rw [←step.2,requests,visited_length]

theorem Path.bind {f : X → Program L Y} (first : Path p w x xs)
    (second : Path (f x) w y ys) : Path (p.bind f) w y (xs ++ ys) := by
  filter_upwards [first,second] with d a b
  simp only [requests,Program.eval,Program.bind,Reads.result_bind,visited_bind] at a b ⊢
  rw [a.1,a.2,b.1,b.2]
  exact ⟨rfl,rfl⟩

theorem Path.map (f : X → Y) (path : Path p w x xs) :
    Path (p.map f) w (f x) xs := by
  simpa only [Program.map,List.append_nil] using path.bind (f := fun v => Program.done (f v))
    (Path.done _)

theorem Path.next {f : X → Program L (Option Y)} (first : Path q w (some x) xs)
    (second : Path (f x) w (some y) ys) : Path (thenSome q f) w (some y) (xs ++ ys) :=
  first.bind second

theorem Path.fetch {a : Bytes} {f : RawStream → X}
    (room : fits L a) (result : Program.Gives (L := L) (Adaptive.fetch a f) w x n) :
    Path (L := L) (Adaptive.fetch a f) w x [a] := by
  filter_upwards [result] with d pass
  refine ⟨pass.1,?_⟩
  have ok := (ByteOracle.covers (L := L) a).mpr room
  rw [requests,Program.eval,Adaptive.fetch,dite_eq_left ok,visited,visited,ok.choose_spec]

theorem Path.get {a : Bytes} (room : fits L a) (n : ℕ) :
    Path (L := L) (Adaptive.get a n) w (InputIndexedOracle.bytes w a 0 n) [a] :=
  Path.fetch room (get_ok room n)
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
