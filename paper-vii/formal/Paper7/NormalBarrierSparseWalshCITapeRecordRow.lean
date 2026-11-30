import Paper7.NormalBarrierSparseWalshCITapeRecordTrace

/-! The row boundary consumes one false delimiter, updates the short
state, emits all of that row's output and leaves the reader on the
first cell of the next record. -/
namespace Paper7.NormalBarrier.SparseWalshCI.RecordScan
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation

def afterState (f:Ops) (seed:Bool) (s row:Word):=if seed then f.next_ s row else row
def afterChunk (f:Ops) (seed:Bool) (s row:Word):=if seed then f.write_ s row else f.begin_ row
theorem one_row (f:Ops) (M:ℕ) (seed:Bool) (s row pre tail y:Word) (c:Pos)
    (al:Aligned c (readState seed s []) pre.length y)
    (sp:s.length≤M) (rp:row.length≤M) (np:(afterState f seed s row).length≤M) (wp:(afterChunk f seed s row).length≤M):
    let x:=pre++(Scratch.Map.record row++tail)
    let ys:=afterChunk f seed s row
    ∃z,Duplex.Path (driver f) x (room M) c z ((Scratch.Map.record row).length+ys.length) ∧
      Aligned z (readState true (afterState f seed s row) []) (pre++Scratch.Map.record row).length (y++ys) := by
  let x:=pre++(Scratch.Map.record row++tail)
  let ys:=afterChunk f seed s row
  let out:=afterState f seed s row
  let marked:=pre++Scratch.Map.pairs row
  let whole:=pre++Scratch.Map.record row
  have data:=input_bits f M seed s row pre [] (false::tail) y c al sp (by simpa using rp)
  have eq_:pre++(Scratch.Map.pairs row++false::tail)=x:=by simp [x,Scratch.Map.record,List.append_assoc]
  obtain ⟨u,scanned,complete⟩:=data;rw [eq_] at scanned
  have pos:marked.length=pre.length+2*row.length:=by simp [marked,Scratch.Map.pairs_size]
  have ready:Aligned u (readState seed s row) marked.length y:=by simpa only [pos,List.nil_append] using complete
  have marker:=Scratch.Map.raw_here marked tail false
  have same:marked++false::tail=x:=by simp [marked,x,Scratch.Map.record,List.append_assoc]
  rw [same] at marker
  let node:=readState seed s row
  let final_:Buffer:={readState true out [] with pending:=ys}
  have step_:event f node (Duplex.media x marked.length 1) (Duplex.media x marked.length 0)=ret final_ true false:=by
    rw [show Duplex.media x marked.length 1=true from marker.2,show Duplex.media x marked.length 0=false from marker.1];cases seed <;>rfl
  obtain ⟨v,delim,toWrite⟩:=byte f x M ready ⟨sp,rp,Nat.zero_le _⟩ final_ true none step_
  have kpos:(marked.length:ℤ)+Duplex.advance true=whole.length:=by simp [marked,whole,Scratch.Map.record,Duplex.advance];omega
  have current:Aligned v final_ whole.length y:=by simpa only [kpos,Option.toList_none,List.append_nil] using toWrite
  obtain ⟨z,printing,end_⟩:=drain f x M (readState true out []) ys whole.length y v current ⟨np,Nat.zero_le _,wp⟩
  have budget:2*row.length+(1+ys.length)=(Scratch.Map.record row).length+ys.length:=by simp [Scratch.Map.record,Scratch.Map.pairs_size];omega
  exact ⟨z,budget ▸ scanned.chain (delim.chain printing),end_⟩

def process (f:Ops) (s:Word):List Word→Word×Word
  | []=>(s,[])
  | a::as=>let v:=process f (f.next_ s a) as;(v.1,f.write_ s a++v.2)
def Sizes (f:Ops) (M:ℕ) (s:Word):List Word→Prop
  | []=>s.length≤M
  | a::as=>s.length≤M ∧ a.length≤M ∧ (f.write_ s a).length≤M ∧ Sizes f M (f.next_ s a) as
theorem Sizes.stateBound {f:Ops} {M:ℕ} {s:Word} (as_:List Word) (h:Sizes f M s as_):s.length≤M:=by
  cases as_ with | nil=>exact h | cons _ _=>exact h.1

theorem rows (f:Ops) (M:ℕ) (s:Word) (rs:List Word) (pre y:Word) (c:Pos)
    (al:Aligned c (readState true s []) pre.length y) (small:Sizes f M s rs):
    let x:=pre++Scratch.Map.records rs
    let result:=process f s rs
    ∃z,Duplex.Path (driver f) x (room M) c z ((Scratch.Map.records rs).length+result.2.length) ∧
      Aligned z (readState true result.1 []) x.length (y++result.2) ∧ result.1.length≤M := by
  induction rs generalizing s pre y c with
  | nil=>exact ⟨c,by exact .nil _,by simpa [Scratch.Map.records,process] using al,small⟩
  | cons a rs ih=>
    obtain ⟨sp,ap,wp,tail⟩:=small
    let r:=process f (f.next_ s a) rs
    let x:=pre++(Scratch.Map.record a++Scratch.Map.records rs)
    let area:=pre++Scratch.Map.record a
    let out:=y++f.write_ s a
    obtain ⟨v,first,ready⟩:=one_row f M true s a pre (Scratch.Map.records rs) y c al sp ap (tail.stateBound rs) wp
    obtain ⟨z,last,end_,fit⟩:=ih (f.next_ s a) area out v ready tail
    have same:area++Scratch.Map.records rs=x:=by simp [area,x,List.append_assoc]
    rw [same] at last end_
    have qty:(Scratch.Map.record a).length+(f.write_ s a).length+((Scratch.Map.records rs).length+r.2.length)=
        (Scratch.Map.records (a::rs)).length+(process f s (a::rs)).2.length:=by
      simp only [Scratch.Map.records,List.flatMap_cons,List.length_append,process,r];omega
    exact ⟨z,qty ▸ first.chain last,by simpa only [out,List.append_assoc] using end_,fit⟩

end Paper7.NormalBarrier.SparseWalshCI.RecordScan
#print axioms Paper7.NormalBarrier.SparseWalshCI.RecordScan.rows

