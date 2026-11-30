import Paper7.NormalBarrierSparseWalshCITapeGroupSigned
import Paper7.MainUniformTaylorMismatch

/-! A short-state ordinary row machine splits channels into actual
fixed-width signed coefficients. The channel count is unary and the
potentially exponential bin address is stored as a binary word. -/
namespace Paper7.NormalBarrier.SparseWalshCI.FieldScan
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform Numbers

structure State where
  tag:Word
  bits:ℕ
  channel:ℕ
  index:ℕ
  data_:Word
def code (s:State):=Files.pair s.tag (Files.pair (tally s.bits) (Files.pair (tally s.channel)
  (Files.pair (SignedGroup.word (s.bits+1) s.index) s.data_)))
def init (tag:Word) (b:ℕ):State:=⟨tag,b,0,0,[]⟩
def complete (s:State):Bool:=decide (s.data_.length=s.bits)
def next (s:State):Option Bool→State
  | none=>{s with channel:=s.channel+1,index:=0,data_:=[]}
  | some b=>if complete s then {s with index:=s.index+1,data_:=[]} else {s with data_:=s.data_++[b]}
def emit (s:State):Option Bool→Word
  | none=>[]
  | some b=>if complete s then Scratch.Map.record (code {s with data_:=s.data_++[b]}) else []
def spec:TapeFold.Spec State (Option Bool):=⟨code,Option.toList,fun _=>[],next,emit,fun _=>[]⟩

theorem pack {α:Type} {s:α→Word} {tag tail:α→Word} {b ch i:α→ℕ}
    (held:Computes s tag) (dim:N s b) (channel:N s ch)
    (address:Words.Out s (fun x=>b x+1) (fun x=>(i x:ℤ))) (acc:Computes s tail):
    Computes s (fun x=>code ⟨tag x,b x,ch x,i x,tail x⟩):=held.both (dim.both (channel.both (address.both acc)))

theorem start_file {α:Type} {s tag:α→Word} {b:α→ℕ} (held:Computes s tag) (width:N s b):
    Computes s (fun x=>code (init (tag x) (b x))) :=
  pack held width (const s 0) (Taylor.zero_ s _ (plus width (const s 1))) (constant s []).computes

theorem local_:TapeFold.Ordinary spec := by
  let src:=TapeFold.pair spec
  let s:=fun q:State×Option Bool=>q.1
  let r:=fun q:State×Option Bool=>q.2
  have a:Computes src src:=(copy src).computes
  have st:Computes src (code∘s):=a.first
  have atom:Computes src (Option.toList∘r):=a.second
  have tag:Computes src (State.tag∘s):=st.first
  have dim:N src (State.bits∘s):=st.second.first
  have ch:N src (State.channel∘s):=st.second.second.first
  have pos:Words.Out src (fun z=>(s z).bits+1) (fun z=>((s z).index:ℤ)):=st.second.second.second.first
  have acc:Computes src (State.data_∘s):=st.second.second.second.second
  have null:Computes src (fun z=>[(r z).isNone]):=by
    apply (ShortFiles.empty_ atom).congr;intro q;change [(r q).toList.isEmpty]=[_];cases r q <;>rfl
  have bitfile:Computes src (fun z=>[(r z).getD false]):=by
    apply (ShortFiles.front atom).congr;intro q;change [((r q).toList.headD false)]=[_];cases r q <;>rfl
  have width:=plus dim (const src 1)
  have zero:=Taylor.zero_ src _ width
  have one:=Taylor.one_ src _ (fun _=>Nat.succ_pos _) width
  have inc:Words.Out src (fun z=>(s z).bits+1) (fun z=>(((s z).index+1:ℕ):ℤ)):=by
    apply (Words.arithmetic src _ _ _ .add pos one).congr;intro z;simp [Words.operation]
  have empty_:Computes src (fun _=>[]):=(constant src []).computes
  have test:Computes src (fun z=>[complete (s z)]):=equals (ShortFiles.length_ acc) dim
  have buffer:=acc.append bitfile
  have reset:=pack tag dim (plus ch (const src 1)) (i:=fun _=>0) zero empty_
  have closed:=pack tag dim ch inc empty_
  have pushed:=pack tag dim ch pos buffer
  have advance:Computes src (fun z=>code (next (s z) (r z))):=by
    apply (Loops.choose null reset (Loops.choose test closed pushed)).congr
    intro z;cases h:r z with
    | none=>simp [next]
    | some b=>cases h':complete (s z) <;>simp [h',next]
  have print:Computes src (fun z=>emit (s z) (r z)):=by
    apply (Loops.choose null empty_ (Loops.choose test (TapeGroup.boxed pushed) empty_)).congr
    intro z;cases h:r z with
    | none=>simp [emit]
    | some b=>cases h':complete (s z) <;>simp [h,h',emit]
  exact ⟨(constant code []).computes,advance,print,(constant code []).computes⟩

end Paper7.NormalBarrier.SparseWalshCI.FieldScan
#print axioms Paper7.NormalBarrier.SparseWalshCI.FieldScan.local_

