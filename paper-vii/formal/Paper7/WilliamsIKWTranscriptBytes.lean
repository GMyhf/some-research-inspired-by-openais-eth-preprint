import Paper7.WilliamsIKWProtocolInterface

/-! The challenge prefix on tape is the actual row-major C1 input. The new
challenge occupies the last field, including in the first round. -/
noncomputable section
namespace Paper7.WilliamsIKW.Transcript
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitEncoding ReductionLanguages FiniteThreshold

def input (x:Input) (Q:ℕ) (m:Word) (i:ℕ) (history:Word):Word:=
  Files.pair (Fields.bits x) (Files.pair (tally Q) (Files.pair m (Files.pair (tally i) history)))
def context (x:Input) (Q:ℕ) (m:Word) (i:ℕ):Word:=input x Q m i []

theorem contextual (x:Input) (Q:ℕ) (m:Word) (i:ℕ) (w:Word):
    context x Q m i++w=input x Q m i w:=by
  simp [context,input,Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]

def prior {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q):Word:=
  (List.ofFn (fun j:Fin i.val=>Code.field (bits Q) (r ⟨j.val,j.isLt.trans i.isLt⟩).val)).flatten

def history {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q) (z:Fin Q):Word:=
  prior i r++Code.field (bits Q) z.val

def value {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q) (z:Fin Q)
    (j:Fin (i.val+1)):Fin Q:=
  if h:j.val < i.val then r ⟨j.val,h.trans i.isLt⟩ else z

theorem query_row {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q) (z:Fin Q)
    (a:Fin (i.val+1)) (b:Fin (bits Q)):
    query i r z (finProdFinEquiv (a,b))=digits (bits Q) (value i r z a).val b:=by
  have eq_:=finProdFinEquiv.symm_apply_apply (a,b)
  have one:(finProdFinEquiv (a,b)).val/bits Q=a.val:=
    congrArg (fun t:Fin (i.val+1)×Fin (bits Q)=>t.1.val) eq_
  have two:(⟨(finProdFinEquiv (a,b)).val%bits Q,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin (bits Q))=b:=
    congrArg Prod.snd eq_
  unfold query value
  dsimp only
  simp only [one,two]
  split <;> rfl

theorem query_bytes {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q) (z:Fin Q):
    List.ofFn (query i r z)=history i r z:=by
  rw [List.ofFn_mul]
  have index (a:Fin (i.val+1)) (b:Fin (bits Q)) (h):
      (⟨a.val*bits Q+b.val,h⟩:Fin (span i.val Q))=finProdFinEquiv (a,b):=by
    apply Fin.ext
    change a.val*bits Q+b.val=b.val+bits Q*a.val
    ring
  have row (a:Fin (i.val+1)):
      List.ofFn (fun b:Fin (bits Q)=>query i r z (finProdFinEquiv (a,b)))=
        Code.field (bits Q) (value i r z a).val:=congrArg List.ofFn (funext (query_row i r z a))
  simp_rw [index,row]
  rw [List.ofFn_succ_last,List.flatten_append]
  simp [history,prior,value]

theorem history_length {S:Shape} {n Q:ℕ} (i:Fin (S.rounds.at_ n)) (r:Challenges S n Q) (z:Fin Q):
    (history i r z).length=span i.val Q:=by rw [←query_bytes,List.length_ofFn]

end Paper7.WilliamsIKW.Transcript
#print axioms Paper7.WilliamsIKW.Transcript.query_bytes
#print axioms Paper7.WilliamsIKW.Transcript.history_length
