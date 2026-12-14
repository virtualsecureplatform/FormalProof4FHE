module
public import FormalProof4FHE.HasteBoots.WhirCompletion

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirScalarPool
open InputIndexedOracle NativeTranscript ObservationReplay Filter
open NativeRootMessage (Digest)
open WhirCompletion (eligible pool poolKeys inputs index at_index)
open WhirRowSearch (streamKey source sampled)
open WhirRowReplay (collect collect_done)
open WhirSharedMachine (shared)
open NativeFields (goldilocksModulus)
open TranscriptFrame (littleEndian)
open scoped Classical
noncomputable section

def suffix (x : Input) := x.drop (x.length - 8)

theorem last (tr : Transcript) (kind : Fin 9) (tag pre : Input) (n : ℕ) :
    suffix (absorb tr kind tag (pre ++ littleEndian 8 n)).input = littleEndian 8 n := by
  have tail (a : Input) : suffix (a ++ littleEndian 8 n) = littleEndian 8 n := by
    rw [suffix,List.length_append,TranscriptFrame.littleEndian_length,Nat.add_sub_cancel,List.drop_left]
  unfold absorb TranscriptFrame.encode TranscriptFrame.sized
  simp only [← List.append_assoc,← List.cons_append]
  exact tail _

theorem request (tr : Transcript) (tag : Input) (n : ℕ) :
    suffix (requestInput tr tag n) = littleEndian 8 n :=
  last tr 2 tag [] n

variable (pr : Digest) (tag xs : Input)

theorem separate (t : ℕ) : eligible t (streamKey pr tag xs) := by
  constructor
  · unfold streamKey source TypedFieldRequest.scalarPhase beginField NativeExtensionRequest.prepare
      TypedFieldRequest.prepare appendBytes absorb
    simp only [WriterT.run_mk,List.length_append,TranscriptFrame.encode_length]
    omega
  intro s n eq
  have endKey : suffix (streamKey pr tag xs) = littleEndian 8 4 :=
    last _ 4 tag (littleEndian 16 goldilocksModulus) 4
  rw [eq,WhirJointQueries.queryInput,request] at endKey
  have h := congrArg Fin.val (List.cons.inj (show
    (⟨t * 8 % 256,by omega⟩ : Byte) :: littleEndian 7 (t * 8 / 256) =
      ⟨4,by decide⟩ :: littleEndian 7 0 from endKey)).1
  change t * 8 % 256 = 4 at h
  omega

theorem coordinate (u : World) (j : ℕ) :
    ∀ᶠ m in atTop, ∀ v, Agrees (shared v) (pool m u) →
      v (.inl (streamKey pr tag xs,j)) = u (.inl (streamKey pr tag xs,j)) := by
  let x := streamKey pr tag xs
  filter_upwards [eventually_gt_atTop (index x),eventually_gt_atTop j] with m hi hj
  intro v h
  have hx : x ∈ poolKeys m := List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨index x,List.mem_range.mpr hi,at_index x⟩,decide_eq_true (separate pr tag xs)⟩
  have e := h _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  change bytes v x 0 (bytes u x 0 m).length = bytes u x 0 m at e
  rw [show (bytes u x 0 m).length = m from List.length_ofFn] at e
  have same := congrFun (List.ofFn_inj.mp e) ⟨j,hj⟩
  simpa [block,x,shake] using same

theorem collected (u : World) (f : ℕ) :
    ∀ᶠ m in atTop, ∀ v, Agrees (shared v) (pool m u) →
      (collect pr tag f xs v).run = (collect pr tag f xs u).run := by
  let prog := NativeFieldVector.collect goldilocksModulus f
    (NativeFieldVector.initial (source pr tag xs) 4)
  let coords := footprint (OracleProgram.run prog u).run.2
  have each (c : ↥coords) :
      ∀ᶠ m in atTop, ∀ v, Agrees (shared v) (pool m u) → v c.val = u c.val := by
    obtain ⟨c,hc⟩ := c
    obtain ⟨o,ho,mem⟩ := Finset.mem_biUnion.mp hc
    have obs := List.mem_toFinset.mp ho
    rw [NativeFieldVector.run_collect] at obs
    obtain ⟨off,ys,rfl⟩ := NativeFieldObservationScope.execute_only _ _ _ _ _ obs
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
    exact coordinate pr tag xs u (off + j)
  filter_upwards [eventually_all.mpr each] with m hm
  intro v h
  exact replay_of_same (OracleProgram.run_replay prog) u v (fun c hc => hm ⟨c,hc⟩ v h)

theorem sampled_again {u : World} {z : WhirGoldFour.K}
    (hit : sampled pr tag xs (shared u) z) :
    ∀ᶠ m in atTop, ∀ v, Agrees (shared v) (pool m u) → sampled pr tag xs (shared v) z := by
  obtain ⟨f,st,tr,done,rfl⟩ := hit
  have status := NativeFieldVector.request_status goldilocksModulus f
    (NativeExtensionRequest.prepare (TypedFieldRequest.prepare ⟨xs,pr⟩ .scalar) 4 7) tag 4 (shared u)
  change NativeFieldVector.StatusValid (WhirRowSearch.draw pr tag xs f (shared u)).1 at status
  change (WhirRowSearch.draw pr tag xs f (shared u)).1 = _ at done
  rw [done] at status
  change st.remaining = 0 at status
  filter_upwards [collected pr tag xs u f] with m hm
  intro v h
  have eq := (congrArg Prod.fst (hm v h)).trans
    (collect_done pr tag f (pre := xs) (u := u) (tr := tr) le_rfl done)
  unfold collect at eq
  rw [NativeFieldVector.run_collect] at eq
  refine ⟨f,st,(finishField (shared v) st.phase).run.1,?_,rfl⟩
  unfold TypedFieldRequest.extension NativeExtensionRequest.request
  simp only [one_mul,NativeFieldVector.run_request,NativeFieldVector.driveExecute,
    WhirSharedMachine.collect_shared]
  change (NativeFieldVector.finishExecute (shared v)
    (NativeFieldVector.execute goldilocksModulus f (NativeFieldVector.initial (source pr tag xs) 4) v).1).1 = _
  rw [eq,NativeFieldVector.finishExecute,ite_eq_left status]

end
end FormalProof4FHE.HasteBoots.WhirScalarPool
