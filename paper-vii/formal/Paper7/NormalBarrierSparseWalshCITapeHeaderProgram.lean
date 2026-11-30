import Paper7.NormalBarrierSparseWalshCITapeByteFold
import Paper7.NormalBarrierSparseWalshCITapeGroupDriver

/-! Read the unary length and short saved caller field of a standard
pair. After emitting a computed header, turn every escaped channel bit
into a singleton row and every channel delimiter into an empty row. -/
namespace Paper7.NormalBarrier.SparseWalshCI.HeaderScan
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform Numbers
inductive Phase | count | take | gap | bit deriving DecidableEq,Fintype
def label:Phase→Word | .count=>[false,false] | .take=>[false,true] | .gap=>[true,false] | .bit=>[true,true]
structure State where
  phase:Phase
  rem:ℕ
  data_:Word
def code (h:State):=Files.pair (label h.phase) (Files.pair (tally h.rem) h.data_)
def counter (n:ℕ):State:=⟨.count,n,[]⟩
def take_ (n:ℕ) (raw:Word):State:=⟨.take,n,raw⟩
def gap:State:=⟨.gap,0,[]⟩
def bit:State:=⟨.bit,0,[]⟩
def step (h:State) (b:Bool):State:=match h.phase with
  | .count=>if b then counter (h.rem+1) else if h.rem=0 then gap else take_ h.rem []
  | .take=>if h.rem=1 then gap else take_ (h.rem-1) (h.data_++[b])
  | .gap=>if b then bit else gap
  | .bit=>gap
def write (F:Word→Word) (h:State) (b:Bool):Word:=match h.phase with
  | .count=>if b then [] else if h.rem=0 then Scratch.Map.record (F []) else []
  | .take=>if h.rem=1 then Scratch.Map.record (F (h.data_++[b])) else []
  | .gap=>if b then [] else [false]
  | .bit=>[true,b,false]
def prog (F:Word→Word):TapeFold.Spec State Bool:=⟨code,ByteRows.row,fun _=>[],step,write F,fun _=>[]⟩

theorem phase_select {α:Type} {src:α→Word} {p:α→Phase} (input:Computes src (label∘p)) (v:Phase→α→Word)
    (each:∀k,Computes src (v k)):Computes src (fun x=>v (p x) x) := by
  have uniq:Function.Injective label:=by decide
  have flag (k:Phase):Computes src (fun x=>[decide (p x=k)]):=input.then_ ((FiniteDriver.table label (fun q=>[decide (q=k)]) uniq).reindex p)
  apply (Loops.choose (flag .count) (each .count) (Loops.choose (flag .take) (each .take) (Loops.choose (flag .gap) (each .gap) (each .bit)))).congr
  intro x;cases p x <;>rfl
theorem coded {α:Type} {src:α→Word} {n:α→ℕ} {data_:α→Word} (k:Phase) (num:N src n) (body:Computes src data_):
    Computes src (fun q=>code ⟨k,n q,data_ q⟩):=(constant src (label k)).computes.both (num.both body)

theorem local_ (F:Word→Word) (fun_:Computes id F):TapeFold.Ordinary (prog F) := by
  let src:=TapeFold.pair (prog F)
  let s:=fun q:State×Bool=>q.1
  let b:=fun q:State×Bool=>q.2
  have all_:Computes src src:=(copy src).computes
  have st:Computes src (code∘s):=all_.first
  have phase:Computes src (label∘State.phase∘s):=st.first
  have n:N src (State.rem∘s):=st.second.first
  have x:Computes src (State.data_∘s):=st.second.second
  have bv:Computes src (fun q=>[b q]):=all_.second
  have empty_:Computes src (fun _=>[]):=(constant src []).computes
  have zero:=equals n (const src 0);have one:=equals n (const src 1)
  have gap_:Computes src (fun _=>code gap):=(constant src (code gap)).computes
  have bit_:Computes src (fun _=>code bit):=(constant src (code bit)).computes
  have add:=x.append bv
  have enter:=Loops.choose zero gap_ (coded .take n empty_)
  have count:=Loops.choose bv (coded .count (plus n (const src 1)) empty_) enter
  have take:=Loops.choose one gap_ (coded .take (minus n (const src 1)) add)
  let nextBranch:Phase→State×Bool→Word:=fun p q=>code (step {s q with phase:=p} (b q))
  have step_:Computes src (fun q=>code (step (s q) (b q))):=by
    apply (phase_select phase nextBranch ?_).congr
    · intro q;rfl
    · intro p;cases p with
      | count=>apply count.congr;intro q;cases hb:b q <;>by_cases hn:(s q).rem=0 <;>simp [nextBranch,step,hb,hn,counter,take_]
      | take=>apply take.congr;intro q;by_cases hn:(s q).rem=1 <;>simp [nextBranch,step,hn,take_]
      | gap=>apply (Loops.choose bv bit_ gap_).congr;intro q;cases hb:b q <;>simp [nextBranch,step,hb]
      | bit=>exact gap_
  have h0:Computes src (fun _=>Scratch.Map.record (F [])):=(constant src _).computes
  have hx:=TapeGroup.boxed (add.then_ (fun_.reindex (fun q=>(s q).data_++[b q])))
  let putBranch:Phase→State×Bool→Word:=fun p q=>write F {s q with phase:=p} (b q)
  have emit:Computes src (fun q=>write F (s q) (b q)):=by
    apply (phase_select phase putBranch ?_).congr
    · intro q;rfl
    · intro p;cases p with
      | count=>apply (Loops.choose bv empty_ (Loops.choose zero h0 empty_)).congr;intro q;simp [putBranch,write]
      | take=>apply (Loops.choose one hx empty_).congr;intro q;simp [putBranch,write]
      | gap=>exact Loops.choose bv empty_ (constant src [false]).computes
      | bit=>exact (constant src [true]).computes.append (bv.append (constant src [false]).computes)
  exact ⟨(constant code []).computes,step_,emit,(constant code []).computes⟩

end Paper7.NormalBarrier.SparseWalshCI.HeaderScan
#print axioms Paper7.NormalBarrier.SparseWalshCI.HeaderScan.local_

