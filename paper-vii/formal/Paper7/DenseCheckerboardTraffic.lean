import Paper7.DenseCheckerboardAddressSize

/-! Charge the list of specified requests to one and the same raw
input. The address includes one field for every actual packet,
residue and mode at the original word width. -/
noncomputable section
namespace Paper7.DenseGridPrice.Indexed.GridInput
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.Storage DenseCreation
open NativePhysicalSlots.Packing MainUniform MainUniform.Numbers Physical
set_option maxHeartbeats 700000
variable {C U:ℕ}
def rawLength (x:Item_ C U):ℕ:=x.1.data.file.length
theorem compact:Small (rawLength (C:=C) (U:=U)) (fun x=>brief x.1.data x.2 |>.length):=by
  let q:=fun x:Item_ C U=>address (task x)
  have scales:Small (@rawLength C U) (fun x=>scale x.1.data.w):=by
    obtain ⟨A,e,h⟩:=root_scale
    exact ⟨A,e,fun x=>h x.1.data⟩
  have wires:Small (@rawLength C U) (fun x=>(q x).m):=by
    refine scales.of_le (fun x=>?_);change x.1.data.E≤scale x.1.data.w
    rw [x.1.data.wire_count];exact Nat.le_add_left .. 
  exact ticket_size (@rawLength C U) q C scales wires (fun x=>x.1.pcap)
namespace Batch
def bounded (C U A e:ℕ):={u:Batch C U//u.size_≤A*(u.base.data.file.length+1)^e}
theorem paid (A e:ℕ):Small (fun x:bounded C U A e=>x.val.base.data.file.length) (fun x=>x.val.source.length):=by
  let X:=bounded C U A e
  let n:=fun x:X=>x.val.base.data.file.length
  have k:Small n (fun x=>x.val.size_):=⟨A,e,fun x=>x.property⟩
  obtain ⟨a,d,yes⟩:=compact (C:=C) (U:=U)
  have size_:Small n (fun x=>2*(a*(n x+1)^d)+1):=((Small.const n 2).mul ((Small.same n).polynomial a d)).add (Small.const n 1)
  have arr:Small n (fun x=>x.val.names.length):=by
    apply (k.mul size_).of_le;intro x
    unfold names Records.serial;rw [List.length_flatMap,List.map_ofFn,Fin.sum_ofFn]
    calc
      _≤∑_j:Fin x.val.size_,(2*(a*(n x+1)^d)+1):=by
        apply Finset.sum_le_sum;intro j _
        simp only [Records.box_bound]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (yes (x.val.request j))) 1
      _=_:=by simp [n]
  apply Small.pair (Small.same n) (Small.pair _ arr)
  simpa only [tally,List.length_replicate] using k
theorem all_paid (A e:ℕ) (later:limit C U):
    ∃M:ReductionLanguages.Decider,∃o:Fin M.k,∃J h:ℕ,∀x:bounded C U A e,
      ∃t≤J*(x.val.base.data.file.length+1)^h,
        NativeDfsControl.FileCall.Returns M o (CircuitLanguages.Fields.word x.val.source)
          (CircuitLanguages.Fields.word x.val.output) t (J*(x.val.base.data.file.length+1)^h):=by
  obtain ⟨M,o,c,d,run_⟩:=machine later
  obtain ⟨J,h,price⟩:=(paid (C:=C) (U:=U) A e).polynomial c d
  refine ⟨M,o,J,h,?_⟩;intro x;obtain ⟨t,ht,done_⟩:=run_ x.val
  exact ⟨t,ht.trans (price x),NativeDfsControl.Files.space_mono done_ (price x)⟩
end Batch
end Paper7.DenseGridPrice.Indexed.GridInput
#print axioms Paper7.DenseGridPrice.Indexed.GridInput.compact
#print axioms Paper7.DenseGridPrice.Indexed.GridInput.Batch.all_paid
