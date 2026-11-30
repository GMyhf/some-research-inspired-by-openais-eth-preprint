import Paper7.NormalBarrierSparseWalshCITapeRecordFile

/-! Typed short-state record folds have one ordinary machine. Only the
initial state and each individual row operation are short, and the
record list can be arbitrarily long. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeFold
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Spec (S R:Type) where
  state:S→Word
  row:R→Word
  begin_:S→Word
  next_:S→R→S
  emit:S→R→Word
  end_:S→Word
def pair (f:Spec S R) (a:S×R):=Files.pair (f.state a.1) (f.row a.2)
structure Ordinary (f:Spec S R):Prop where
  begin_:Computes f.state f.begin_
  next_:Computes (pair f) (fun a=>f.state (f.next_ a.1 a.2))
  emit:Computes (pair f) (fun a=>f.emit a.1 a.2)
  end_:Computes f.state f.end_

def process (f:Spec S R) (s:S):List R→S×Word
  | []=>(s,[])
  | r::rs=>let z:=process f (f.next_ s r) rs;(z.1,f.emit s r++z.2)
def sizes (f:Spec S R) (M:ℕ) (s:S):List R→Prop
  | []=>(f.state s).length≤M
  | r::rs=>(f.state s).length≤M ∧ (f.row r).length≤M ∧ (f.emit s r).length≤M ∧ sizes f M (f.next_ s r) rs
def file (f:Spec S R) (s:S) (rs:List R):=RecordScan.file (f.state s) (rs.map f.row)
def result (f:Spec S R) (s:S) (rs:List R):=let z:=process f s rs;f.begin_ s++(z.2++f.end_ z.1)

structure Agrees (f:Spec S R) (g:RecordScan.Ops):Prop where
  begin_ : ∀s,g.begin_ (f.state s)=f.begin_ s
  next_ : ∀s r,g.next_ (f.state s) (f.row r)=f.state (f.next_ s r)
  emit : ∀s r,g.write_ (f.state s) (f.row r)=f.emit s r
  end_ : ∀s,g.end_ (f.state s)=f.end_ s

theorem extend_ {f:Spec S R} (h:Ordinary f):∃g:RecordScan.Ops,RecordScan.Ordinary g ∧ Agrees f g := by
  obtain ⟨i,hi,vi⟩:=ShortFiles.extension h.begin_
  obtain ⟨n,hn,vn⟩:=ShortFiles.extension h.next_
  obtain ⟨o,ho,vo⟩:=ShortFiles.extension h.emit
  obtain ⟨l,hl,vl⟩:=ShortFiles.extension h.end_
  let p:=fun a:Word×Word=>Files.pair a.1 a.2
  refine ⟨⟨i,fun a b=>n (Files.pair a b),fun a b=>o (Files.pair a b),l⟩,⟨hi,hn.reindex p,ho.reindex p,hl⟩,?_⟩
  exact ⟨vi,fun a b=>vn (a,b),fun a b=>vo (a,b),vl⟩

theorem agree_process {f:Spec S R} {g:RecordScan.Ops} (h:Agrees f g) (s:S) (rs:List R):
    RecordScan.process g (f.state s) (rs.map f.row)=(f.state (process f s rs).1,(process f s rs).2) := by
  induction rs generalizing s with
  | nil=>rfl
  | cons r rs ih=>simp only [List.map_cons,RecordScan.process,process,h.next_,h.emit,ih]

theorem agree_sizes {f:Spec S R} {g:RecordScan.Ops} (h:Agrees f g) (M:ℕ) (s:S) (rs:List R):
    RecordScan.Sizes g M (f.state s) (rs.map f.row)↔sizes f M s rs := by
  induction rs generalizing s with
  | nil=>rfl
  | cons r rs ih=>simp only [List.map_cons,RecordScan.Sizes,sizes,h.next_,h.emit,ih]

theorem physical (f:Spec S R) (h:Ordinary f):∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀(M:ℕ) (s:S) (rs:List R),
    sizes f M s rs→(f.begin_ s).length≤M→(f.end_ (process f s rs).1).length≤M→
    ∃t≤((file f s rs).length+(result f s rs).length+4)*(A*(M+1)^e),
      FileCall.Returns D o (Fields.word (file f s rs)) (Fields.word (result f s rs)) t t := by
  obtain ⟨g,real,agree⟩:=extend_ h
  obtain ⟨D,o,A,e,all⟩:=RecordScan.physical g real
  refine ⟨D,o,A,e,?_⟩;intro M s rs bounded first last
  have eq_:RecordScan.result g (f.state s) (rs.map f.row)=result f s rs:=by
    simp only [RecordScan.result,result,agree_process agree,agree.begin_,agree.end_]
  have r:=all M (f.state s) (rs.map f.row) ((agree_sizes agree M s rs).2 bounded) (by rwa [agree.begin_])
    (by rwa [agree_process agree,agree.end_])
  simpa only [file,eq_] using r

end Paper7.NormalBarrier.SparseWalshCI.TapeFold
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeFold.physical

