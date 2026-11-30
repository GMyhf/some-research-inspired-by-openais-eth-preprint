import Paper7.NormalBarrierSparseWalshCITapeFieldProgram
import Paper7.NormalBarrierSparseWalshCITapeRecordSegments

/-! Reading one field consumes exactly B+1 singleton bit rows,
emits its original complete coefficient with the current channel
and binary bin index, and advances that index by one. -/
namespace Paper7.NormalBarrier.SparseWalshCI.FieldScan
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
def limit (tag:Word) (b ch:ℕ):=4*tag.length+10*b+4*ch+20
theorem size (s:State):(code s).length=2*s.tag.length+4*s.bits+2*s.channel+s.data_.length+6 := by
  simp only [code,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,SignedGroup.word,NativeBinary.encode_length];omega

theorem head (tag:Word) (b ch i cap:ℕ) (raw:Word) (pos:ch≤cap) (room:raw.length≤b+1):
    (code ⟨tag,b,ch,i,raw⟩).length≤limit tag b cap ∧
      (Scratch.Map.record (code ⟨tag,b,ch,i,raw⟩)).length≤limit tag b cap := by
  simp only [Scratch.Map.record,List.length_append,Scratch.Map.pairs_size,List.length_singleton,size,limit];omega

theorem event (s t:State) (r:Option Bool) (out:Word) (M:ℕ) (move:next s r=t) (write:emit s r=out)
    (left:(code s).length≤M) (right:(code t).length≤M) (short:r.toList.length≤M) (room:out.length≤M):
    RecordSegments.Runs spec M s t [r] out := by
  have eq_ : spec.next_ s r=t:=move
  have wo : spec.emit s r=out:=write
  rw [←eq_,←wo];exact RecordSegments.one left short (wo ▸ room) (eq_ ▸ right)

theorem field (tag:Word) (B ch cap i:ℕ) (pre xs:Word) (width:pre.length+xs.length=B+1) (space:pre.length≤B) (channel:ch≤cap):
    let M:=limit tag B cap
    let s:=State.mk tag B ch i pre
    let t:=State.mk tag B ch (i+1) []
    let z:=code ⟨tag,B,ch,i,pre++xs⟩
    RecordSegments.Runs spec M s t (xs.map some) (Scratch.Map.record z) := by
  let M:=limit tag B cap
  have unit:1≤M:=by dsimp [M,limit];omega
  induction xs generalizing pre with
  | nil=>simp only [List.length_nil,add_zero] at width;omega
  | cons b bs ih=>
    let old:=State.mk tag B ch i pre
    let buf:=pre++[b]
    have before: (code old).length≤M:=(head _ _ _ _ _ _ channel (by omega)).1
    by_cases last:pre.length=B
    · have nil_:bs=[]:=List.length_eq_zero_iff.mp (by simp only [List.length_cons] at width;omega)
      subst bs
      let done_:=State.mk tag B ch (i+1) []
      have fits:=head tag B ch i cap buf channel (by simp [buf];omega)
      have ok:complete old=true:=by simp [complete,old,last]
      have q:=event old done_ (some b) (Scratch.Map.record (code ⟨tag,B,ch,i,buf⟩)) M
        (by simp [next,ok,old,done_]) (by simp [emit,ok,buf,old]) before
        (head _ _ _ _ _ _ channel (Nat.zero_le _)).1 unit fits.2
      exact q
    · have fits:buf.length≤B:=by simp [buf];omega
      let middle:=State.mk tag B ch i buf
      have no:complete old=false:=by simp [complete,old,last]
      have first:=event old middle (some b) [] M
        (by simp [next,no,middle,old,buf]) (by simp [emit,no]) before (head _ _ _ _ _ _ channel (by omega)).1 unit (Nat.zero_le _)
      have tail:=ih buf (by simp [buf] at width ⊢;omega) fits
      have both:=RecordSegments.append first tail
      simpa only [buf,List.append_assoc,List.singleton_append,List.nil_append,List.map_cons,old,middle] using both

def addressed (tag:Word) (b ch i:ℕ):List Word→List Word
  | []=>[]
  | v::vs=>code ⟨tag,b,ch,i,v⟩::addressed tag b ch (i+1) vs
def data (tag:Word) (b ch:ℕ):List (List Word)→List Word
  | []=>[]
  | v::vs=>addressed tag b ch 0 v++data tag b (ch+1) vs
def signals (xs:List (List Word)):=xs.flatMap (fun vs=>(vs.flatten.map some)++[none])

theorem fields (tag:Word) (b ch cap i:ℕ) (fs:List Word) (inside:∀v∈fs,v.length=b+1) (room:ch≤cap):
    RecordSegments.Runs spec (limit tag b cap) ⟨tag,b,ch,i,[]⟩ ⟨tag,b,ch,i+fs.length,[]⟩
      (fs.flatten.map some) (Scratch.Map.records (addressed tag b ch i fs)) := by
  induction fs generalizing i with
  | nil=>exact RecordSegments.nil_ _ _ _ (head _ _ _ _ _ _ room (Nat.zero_le _)).1
  | cons v fs ih=>
    have first:=field tag b ch cap i [] v (by simpa using inside v (by simp)) (Nat.zero_le _) room
    have tail:=ih (i+1) (fun z h=>inside z (List.mem_cons_of_mem _ h))
    have both:=RecordSegments.append first tail
    have sum:i+1+fs.length=i+(v::fs).length:=by simp;omega
    simpa only [List.nil_append,List.flatten_cons,List.map_append,addressed,Scratch.Map.records,List.flatMap_cons,sum] using both

end Paper7.NormalBarrier.SparseWalshCI.FieldScan
#print axioms Paper7.NormalBarrier.SparseWalshCI.FieldScan.fields

