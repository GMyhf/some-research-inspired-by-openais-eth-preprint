import Paper7.CircuitFeedbackSearchRun
import Paper7.CircuitFeedbackOriginalShape
import Paper7.NativeDfsReplayFile

namespace Paper7.CircuitBlocks.Feedback.Search
open Boundary Boundary.Source Boundary.BlockEntry NativeBinary CapacityPatternsFinite CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def result (n:ℕ):Option (List Bool)→List Bool
  | none=>false::List.replicate n false
  | some xs=>true::xs

theorem report_file (l:Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (n:ℕ) (z:Option (List Bool))
    (sz:∀x,z=some x→x.length=n) (r:Reports l v m n z):
    view m (l.found.eval v) (n+1)=result n z:=by
  cases z with
  | none=>
    obtain ⟨flag,bits⟩:=r
    have file_:=view_line m (l.found.eval v+1) (List.replicate n false) bits
    rw [List.length_replicate] at file_;rw [view,flag,file_];rfl
  | some xs=>
    obtain ⟨flag,bits⟩:=r
    have file_:=view_line m (l.found.eval v+1) xs bits
    rw [sz xs rfl] at file_;rw [view,flag,file_];rfl

theorem good_choice (p:Graph w g) (k h:ℕ) {xs:List Bool} (got:choice p k h=some xs):
    xs=Successor.data (mask (Successor.subset_ w g xs)) ∧ (Successor.subset_ w g xs).card≤k ∧
      ∀b,Fintype.card ((splitGraph p (mask (Successor.subset_ w g xs))).Priv b)≤h:=by
  have mem_:=List.mem_of_find?_eq_some got
  have len:=Successor.word_length (w+g) k xs mem_
  have eq:=Successor.recover (w:=w) (g:=g) xs len
  have size:Successor.data (mask (Successor.subset_ w g xs))∈Successor.order (w+g) k :=by rw [eq];exact mem_
  have check:judge p h xs=true:=List.find?_some got
  exact ⟨eq.symm,(Successor.candidate_iff ..).mp size,(accepts_iff ..).mp check⟩

theorem absent (p:Graph w g) (k h:ℕ):choice p k h=none ↔
    ¬∃S:Finset (Signal w g),S.card≤k ∧ ∀b,Fintype.card ((splitGraph p (mask S)).Priv b)≤h:=by
  constructor
  · intro none_ yes;obtain ⟨S,sz,ok⟩:=yes
    let x:=Successor.data (mask S)
    apply (List.find?_eq_none.mp none_) x ((Successor.candidate_iff S k).mpr sz)
    change accepts p h (Successor.subset_ w g (Successor.data (mask S)))=true
    rw [Successor.as_set,accepts_iff];exact ok
  · intro no_;cases eq:choice p k h with
    | none=>rfl
    | some x=>have hit:=good_choice p k h eq;exact (no_ ⟨_,hit.2⟩).elim

def payload (p:Graph w g) (o:Fin g) (k h:ℕ):Input:=
  let xs:=source p o
  RawFamily.binarySource (by decide:6≤252) (values xs.length w g (CircuitEncoding.Code.width w g) k h) xs

def width:Term 6:=plus1 (original.W.plus original.G)

theorem prepared:
    ∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∀{w g:ℕ} (p:Graph w g) (out:Fin g) (k h:ℕ),
    let x:=payload p out k h;let space:=C*(x.1+1)^e;let R:=result (w+g) (choice p k h)
    ∃t,t≤(volume (w+g) k+1)*space ∧
      NativeDfsReplayExport.Saved (round original) original.found width D o x t space R:=by
  obtain ⟨D,o,C,e,work⟩:=NativeDfsReplayExport.standard (by decide:6≤252) [false] (round original) (.var 0) original.found width
  refine ⟨D,o,C,e,?_⟩;intro w g p out k h
  let xs:=source p out;let n:=w+g;let v:=values xs.length w g (CircuitEncoding.Code.width w g) k h
  let m:=memory (false::xs);let old:=iterateRows ((round original).rows v) m;let x:=payload p out k h
  let space:=C*(x.1+1)^e;let z:=choice p k h
  obtain ⟨valid,raw,init,clear⟩:=shape p out k h
  obtain ⟨s,cap,more,done_,report⟩:=complete_ original v p m valid raw init
  have clock:s+2≤volume (w+g) k+1:=Nat.succ_le_succ cap
  obtain ⟨t,fee,finish⟩:=work v xs s rfl clear more done_
  have r:Reports original v (old (s+1)) n z:=report
  have len:∀a,z=some a→a.length=n:=fun a got=>Successor.word_length n k a (List.mem_of_find?_eq_some got)
  have stdout:view (old (s+1)) (original.found.eval v) (width.eval v)=result n z:=report_file original v _ n z len r
  refine ⟨t,fee.trans (Nat.mul_le_mul_right space clock),?_⟩
  rw [←stdout];exact finish

end Paper7.CircuitBlocks.Feedback.Search
#print axioms Paper7.CircuitBlocks.Feedback.Search.prepared
#print axioms Paper7.CircuitBlocks.Feedback.Search.absent
#print axioms Paper7.CircuitBlocks.Feedback.Search.good_choice

