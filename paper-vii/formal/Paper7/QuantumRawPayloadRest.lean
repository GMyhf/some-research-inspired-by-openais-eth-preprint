import Paper7.QuantumRawPayloadBytes

/-! A fixed ordinary transducer removes the raw request's entire eight-track
envelope, with no public bound on how many payload bits follow the fields. -/
noncomputable section
namespace Paper7.QuantumRawPayload
open NativePhysicalSlots.Stream NativeBinary NativeDfsControl.Files
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter PermissionBareRecordRelation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def matched (hk:k≤252) (a:Term d):Rel d:=if key hk then .read a else .not (.read a)
theorem matched_ (hk:k≤252) (a:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (C:ℕ) (room:a.eval v<C):
    (matched hk a).holds v m C↔m (a.eval v:ℕ)=key hk:=by
  cases e:key hk <;>simp [matched,e,Rel.holds,room]
def pointer (hk:k≤252):Term (d+1):=((Term.constant 8).times index).plus (.constant (pin hk).val)
def scan (hk:k≤252) (n:Term d):Plan d:=times n (put (matched hk (pointer hk)))
theorem scanned (hk:k≤252) (xs:List Bool) (n:Term d) (v:Fin d→ℕ) (U:ℕ)
    (exact_:n.eval v=xs.length) (enough:n.eval v≤U):
    text_ U (memory (tail_ hk xs)) (tail_ hk xs).length (scan hk n) v=xs:=by
  classical
  let m:=memory (tail_ hk xs);let C:=(tail_ hk xs).length
  have each_ (i:Fin xs.length):text_ U m C (put (matched hk (pointer hk))) (extend v i.val)=[xs.get i]:=by
    rw [one_];congr 1;apply determined
    have p:(pointer hk).eval (extend v i.val)=8*i.val+(pin hk).val:=by simp only [pointer,Term.plus,Term.times_value,Term.eval,Bin.eval,index_value]
    have room:(pointer hk).eval (extend v i.val)<C:=by rw [p];have h:=(pin hk).isLt;have h':=i.isLt;unfold C;rw [size];omega
    rw [matched_ _ _ _ _ _ room,p];change memory (tail_ hk xs) _=key hk↔xs.get i=true
    rw [stored];have dec:=decoded hk (xs.get i)
    exact ⟨fun eq=>dec.symm.trans (decide_eq_true eq),fun yes=>of_decide_eq_true (dec.trans yes)⟩
  rw [scan,repeat_ _ _ _ _ _ _ enough,exact_,←List.map_coe_finRange,List.flatMap_map]
  calc (List.finRange xs.length).flatMap _=(List.finRange xs.length).flatMap (fun i=>[xs.get i]):=List.flatMap_congr (fun i _=>each_ i)
       _=xs:=by rw [←List.map_eq_flatMap,←List.ofFn_eq_map];exact List.ofFn_get xs
def L:Term 1:=.var 0
def count_:Rel 2:=.pure_ (.eq ((Term.constant 8).times (index.plus (.constant 1))) L.up)
def plan (hk:k≤252):Plan 1:=select_ count_ (scan hk index)
theorem exact (hk:k≤252) (xs:List Bool):let buf:=tail_ hk xs;let v:=fun _:Fin 1=>buf.length
    text_ (buf.length+1) (memory buf) buf.length (plan hk) v=xs:=by
  let buf:=tail_ hk xs;let v:=fun _:Fin 1=>buf.length
  have lo:xs.length<buf.length+1:=by unfold buf;rw [size];omega
  have uniq (j:ℕ) (_:j<buf.length+1):count_.holds (extend v j) (memory buf) buf.length↔j=xs.length:=by
    change 8*(index.eval (extend v j)+1)=L.up.eval (extend v j)↔_
    rw [index_value,Term.lifted];change 8*(j+1)=buf.length↔_;unfold buf;rw [size];omega
  change text_ (buf.length+1) (memory buf) buf.length (plan hk) v=xs
  rw [plan,selected_ _ _ _ _ _ xs.length v lo uniq]
  exact scanned hk xs index (extend v xs.length) (buf.length+1) (index_value v xs.length) (by rw [index_value];omega)
theorem parsed (hk:k≤252):Prints (tail_ hk) id:=by
  let src:=tail_ hk;let v:=fun (xs:List Bool) (_:Fin 1)=>(src xs).length
  have input:=frame src (by decide:1≤252) v src (fun _=>(copy src).length_) (copy src)
  obtain ⟨D,o,f,A,e,clock,result⟩:=physical (by decide:1≤252) .empty (plan hk) (L.plus (.constant 1)) L
  apply input.raw clock;intro xs
  have r:=result (v xs) (src xs) (show 0<(src xs).length+1 from Nat.zero_lt_succ _)
  exact r.trans (exact hk xs)
theorem whole {α:Type u} (hk:k≤252) (v:α→Fin k→ℕ) (xs:α→List Bool):
    Prints (fun a=>rawSource hk (v a) (xs a)) xs:=
  (after_ hk v xs).then_ ((parsed hk).reindex xs)
#print axioms whole
end Paper7.QuantumRawPayload
end
