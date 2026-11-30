import Paper7.NormalBarrierSparseWalshCITapeRecordTyped
import Paper7.NormalBarrierSparseWalshCITapeSortedRows

/-! Read a standard key/payload list, format each short row directly
onto the external radix source, and write the runtime key width once.
The long record file goes through a single streaming fold. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSort
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuotientRecovery.WalshTape
open TapeRadix (Record_)

def rowBytes (r:Record_):=Files.pair r.1 r.2
def formatted (r:Record_):=RadixInput.packed (TapeRadix.row r)
def setup:TapeFold.Spec ℕ Record_:=⟨tally,rowBytes,fun k=>Loader.packet k [],fun k _=>k,fun _ r=>formatted r,fun _=>[]⟩

theorem encoded (r:Record_):formatted r=[true,false]++(r.1.flatMap (fun b=>[false,b])++
    ([true,true]++r.2.flatMap (fun b=>[false,b]))) := by
  simp [formatted,TapeRadix.row,TapeRadix.tag,TapeRadix.fence,TapeRadix.bits,TapeRadix.letter,RadixInput.packed,List.flatMap_map,List.append_assoc]

theorem local_:TapeFold.Ordinary setup := by
  let data:=fun a:ℕ×Record_=>Files.pair (tally a.1) (rowBytes a.2)
  have keep:Computes data (fun a=>tally a.1):=(copy data).computes.first
  have key:Computes data (fun a=>a.2.1):=(copy data).computes.second.first
  have pay:Computes data (fun a=>a.2.2):=(copy data).computes.second.second
  let mark:=fun b:Bool=>[false,b]
  have letters:=fun (p:ℕ×Record_→Word) (h:Computes data p)=>h.then_ (substitute p mark).computes
  have put:Computes data (fun a=>formatted a.2):=by
    apply ((constant data [true,false]).computes.append ((letters _ key).append ((constant data [true,true]).computes.append (letters _ pay)))).congr
    exact fun x=>(encoded x.2).symm
  have init:= (copy tally).computes.append ((constant tally [false]).computes.append (copy tally).computes)
  exact ⟨init.congr (fun x=>by simp [setup,Loader.packet]),keep,put,(constant tally []).computes⟩

theorem packed_size (xs:List RadixInput.Cell_):(RadixInput.packed xs).length=2*xs.length := by
  induction xs with | nil=>rfl | cons a xs ih=>change (RadixInput.packed xs).length+1+1=2*(xs.length+1);omega

theorem row_size (r:Record_):(TapeRadix.row r).length=r.1.length+r.2.length+2:=by simp [TapeRadix.row,TapeRadix.bits];omega

theorem folded (k:ℕ) (rs:List Record_):TapeFold.process setup k rs=(k,RadixInput.packed (TapeRadix.file rs)) := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    change ((TapeFold.process setup k rs).1,formatted r++(TapeFold.process setup k rs).2)=_
    rw [ih];simp only [formatted,TapeRadix.file_cons,RadixInput.packed,List.flatMap_append]

theorem target (k:ℕ) (rs:List Record_):TapeFold.result setup k rs=Loader.packet k (RadixInput.packed (TapeRadix.file rs)):=by
  unfold TapeFold.result;rw [folded]
  simp [setup,Loader.packet,List.append_assoc]

theorem sized (k M:ℕ) (rs:List Record_) (width:k≤M) (rows:∀r∈rs,r.1.length≤M ∧ r.2.length≤M):
    TapeFold.sizes setup (4*M+5) k rs := by
  induction rs with
  | nil=>change (tally k).length≤_;simp only [tally,List.length_replicate];omega
  | cons r rs ih=>
    obtain ⟨key,pay⟩:=rows r (by simp)
    refine ⟨?_,?_,?_,ih (fun a h=>rows a (List.mem_cons_of_mem _ h))⟩
    · change (tally k).length≤_;simp only [tally,List.length_replicate];omega
    · change (Files.pair r.1 r.2).length≤_;rw [NativeDfsLeaf.Product.pair_size];omega
    · change (RadixInput.packed (TapeRadix.row r)).length≤_;rw [packed_size,row_size];omega

theorem input_volume (k:ℕ) (rs:List Record_):(TapeFold.file setup k rs).length≤2*k+1+4*(TapeRadix.file rs).length := by
  have bound (as_:List Record_):(Scratch.Map.records (as_.map rowBytes)).length≤4*(TapeRadix.file as_).length:=by
    induction as_ with
    | nil=>simp [Scratch.Map.records,TapeRadix.file]
    | cons a as_ ih=>
      simp only [List.map_cons,Scratch.Map.records,List.flatMap_cons,List.length_append,TapeRadix.file_cons,row_size,Scratch.Map.record,Scratch.Map.pairs_size,
        List.length_singleton,rowBytes,NativeDfsLeaf.Product.pair_size] at ih ⊢
      omega
  change (Scratch.Map.record (tally k)++Scratch.Map.records (rs.map rowBytes)).length≤_
  simp only [List.length_append,Scratch.Map.record,Scratch.Map.pairs_size,List.length_singleton,tally,List.length_replicate]
  exact Nat.add_le_add_left (bound rs) _

theorem packet_size (k:ℕ) (xs:Word):(Loader.packet k xs).length=2*k+1+xs.length:=by simp [Loader.packet,tally];omega

theorem physical : ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(k M:ℕ) (rs:List Record_),
    k≤M→(∀r∈rs,r.1.length≤M ∧ r.2.length≤M)→
    let x:=TapeFold.file setup k rs
    let l:=(TapeRadix.file rs).length
    ∃t≤(l+k+1)*(A*(M+1)^e),FileCall.Returns D o (Fields.word x) (Fields.word (Loader.packet k (RadixInput.packed (TapeRadix.file rs)))) t t := by
  obtain ⟨D,o,A,e,go⟩:=TapeFold.physical setup local_
  have poly:PolyBound (fun M=>6*(A*(4*M+5+1)^e)):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨B,b,cost⟩:=poly
  refine ⟨D,o,B,b,?_⟩;intro k M rs width rows
  obtain ⟨t,pay,run⟩:=go (4*M+5) k rs (sized k M rs width rows) (by change (Loader.packet k []).length≤_;rw [packet_size];simp;omega) (Nat.zero_le _)
  rw [target] at pay run
  let l:=(TapeRadix.file rs).length
  have vol: (TapeFold.file setup k rs).length+(Loader.packet k (RadixInput.packed (TapeRadix.file rs))).length+4≤(l+k+1)*6:=by
    rw [packet_size,packed_size];have h:=input_volume k rs;dsimp [l];omega
  refine ⟨t,pay.trans ?_,run⟩
  calc
    _ ≤ ((l+k+1)*6)*(A*(4*M+5+1)^e):=Nat.mul_le_mul_right _ vol
    _ = (l+k+1)*(6*(A*(4*M+5+1)^e)):=Nat.mul_assoc .. 
    _ ≤ _:=Nat.mul_le_mul_left _ (cost M)

end Paper7.NormalBarrier.SparseWalshCI.TapeSort
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSort.physical

