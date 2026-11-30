import Paper7.GlobalParityMomentOrderFile
import Paper7.NativePhysicalStreamBytes

/-! All positive principal orders through the ambiguity bound are
tested by a single fixed, variable-bound file loop. Its context is
unchanged while successive signed Bareiss computations use new tapes. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open NativeDfsControl NativeDfsControl.Files NativeDfsBatch GlobalParityBinaryTower
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
structure Replies where
  i:ℕ
  t:ℕ
  positive:0<t
  values:Fin (2*t-1)→(tower i).K
def Replies.m (q:Replies):=width q.i
def Replies.ns (q:Replies):Fin 2→ℕ:=![q.m,q.t]
def Replies.file (q:Replies):=Files.pair (tuple q.ns) (transcript q.i q.values)
abbrev Trial:=Σq:Replies,Fin q.t
def leading (y:Trial):Principal:=⟨y.1.i,y.1.t,y.2.val+1,Nat.zero_lt_succ _,y.2.isLt,y.1.values⟩
def trialFile (y:Trial):=Files.pair y.1.file (tally y.2.val)
def regularAt (q:Replies) (j:ℕ):Bool:=if h:j<q.t then (leading ⟨q,⟨j,h⟩⟩).regular else false
def Replies.flags (q:Replies):Word:=List.ofFn (fun j:Fin q.t=>regularAt q j.val)
theorem reply_number (j:Fin 2):Prints Replies.file (fun q=>tally (q.ns j)):=
  (copy Replies.file).first.then_ (tuple_field Replies.ns j)
theorem trial_input:Prints trialFile (fun y=>(leading y).file):=by
  have base_:Prints trialFile (fun y=>y.1.file):=(copy trialFile).first
  have idx:Prints trialFile (fun y=>tally y.2.val):=(copy trialFile).second
  have fields:Prints trialFile (fun y=>tuple (leading y).ns):=by
    apply tuple_written;intro j;fin_cases j
    · exact base_.then_ ((reply_number 0).reindex Sigma.fst)
    · exact base_.then_ ((reply_number 1).reindex Sigma.fst)
    · exact op2 trialFile _ _ idx idx ((Term.var 0).plus (.constant 1))
  exact fields.both base_.second
theorem orders_file:Computes Replies.file Replies.flags:=by
  have each_:Computes trialFile (fun y=>[regularAt y.1 y.2.val]):=
    (trial_input.computes.then_ (order_file.reindex leading)).congr (fun y=>by rw [regularAt,dif_pos y.2.isLt];rfl)
  have done_:=Computes.batch Replies.file Replies.t (fun q j=>[regularAt q j]) Replies.positive each_
  apply (((copy Replies.file).both (reply_number 1)).computes.then_ done_).congr
  intro q;exact NativePhysicalSlots.Stream.flatten_range _ _
#print axioms orders_file
end Paper7.GlobalParityMoment
end
