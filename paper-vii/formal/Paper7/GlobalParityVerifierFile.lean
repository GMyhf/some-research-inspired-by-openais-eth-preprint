import Paper7.GlobalParityRootRecords
import Paper7.GlobalParityTruthClauses

/-! All chronological gates and every raw truth clause of the original
graph verifier. The order of outgoing edges, incoming edges, root bits
and guarded arcs is exactly the order in the shared source program. -/
namespace Paper7.GlobalParityVerifierFile
open SharedCircuit TruthCNF TruthComposition GlobalParityTruthRecords GlobalParityMatchingRecords HamiltonianVerifier
open scoped Classical
variable {E:Type} [DecidableEq E] {N k:ℕ}
def arc_ (src dst:E→Fin N) (r:Fin N) (e:E):List (Row (Input E N k)):=
  if dst e=r then [.constant true] else
    GlobalParityClockRecords.clock k (fun j=>.inr (src e,j)) (fun j=>.inr (dst e,j))++
      [.input (.inl e),.binary (fun selected ok=>!selected || ok) 0 1]
omit [DecidableEq E] in
theorem arc_file (src dst:E→Fin N) (r:Fin N) (e:E):
    file (arc (k:=k) src dst r e).body=arc_ src dst r e ∧ (arc (k:=k) src dst r e).output.val=0:=by
  by_cases hit:dst e=r
  · have h:arc (k:=k) src dst r e=constant true:=if_pos hit
    rw [h,arc_,if_pos hit];exact ⟨rfl,rfl⟩
  · have h:arc (k:=k) src dst r e=ClockTest.guarded k (fun i=>.inr (src e,i)) (fun i=>.inr (dst e,i)) (.inl e):=if_neg hit
    rw [h,arc_,if_neg hit];exact ⟨GlobalParityClockRecords.guarded ..,rfl⟩
def rows_ (src dst:E→Fin N) (out incoming:Fin N→List E) (r:Fin N) (es:List E):List (Row (Input E N k)):=
  let localRows:=(conjunction (List.ofFn (single out incoming))).map (mapped Sum.inl)
  let root_:=GlobalParityRootRecords.records (List.ofFn (fun j:Fin k=>(Sum.inr (r,j):Input E N k)))
  join (join localRows root_) (conjunction (es.map (arc_ src dst r)))
theorem source (src dst:E→Fin N) (out incoming:Fin N→List E) (r:Fin N) (es:List E):
    file (LinearHamiltonian.compile (k:=k) src dst out incoming r es).body=rows_ src dst out incoming r es:=by
  let m:=MatchingCircuit.compile out incoming
  let a:=LinearHamiltonian.renameInput (fun i:E=>(Sum.inl i:Input E N k)) m
  let b:=ofExpr (rootExpr (E:=E) (k:=k) r)
  let c:=TruthComposition.all (es.map (arc (k:=k) src dst r))
  have av:a.output.val=0:=(GlobalParityTruthRecords.fresh _ _ _ _).trans (allOutput _)
  have bv:b.output.val=0:=(GlobalParityRootRecords.source (I:=E) r k).2
  have cv:c.output.val=0:=allOutput _
  have ma:file a.body=(conjunction (List.ofFn (single out incoming))).map (mapped Sum.inl):=by
    change file (TruthInlining.expand .empty _ m.body).body=_
    rw [renamed,GlobalParityMatchingRecords.original]
  have rb:= (GlobalParityRootRecords.source (I:=E) r k).1
  have ac:file c.body=conjunction (es.map (arc_ (k:=k) src dst r)):=by
    change file (TruthComposition.all _).body=_;rw [all_]
    · simp only [List.map_map,Function.comp_def,fun i=>(arc_file (k:=k) src dst r i).1]
    · intro x hx;obtain ⟨e,_,rfl⟩:=List.mem_map.mp hx;exact (arc_file src dst r e).2
  change file (combine (· && ·) (combine (· && ·) a b) c).body=_
  have h₁:file (combine (· && ·) a b).body=join (file a.body) (file b.body):=by
    rw [combine_,av,bv,join,size,Nat.zero_add]
  have d₀:(combine (· && ·) a b).output.val=0:=rfl
  have end_:file (combine (· && ·) (combine (· && ·) a b) c).body=join (file (combine (· && ·) a b).body) (file c.body):=by
    rw [combine_,d₀,cv,join,size,Nat.zero_add]
  rw [end_,h₁,ma,ac];change join (join _ (file (ofExpr _).body)) _=_;rw [rb];rfl
theorem formula [Fintype E] (src dst:E→Fin N) (out incoming:Fin N→List E) (r:Fin N) (es:List E):
    let C:=LinearHamiltonian.compile (k:=k) src dst out incoming r es
    DefinitionalCNF.rename (GlobalParityTruthClauses.address C.length) (LinearHamiltonian.base src dst out incoming r es k)=
      GlobalParityTruthClauses.clauses 0 (rows_ src dst out incoming r es)++[[(.inr (C.length-1),true)]]:=by
  let C:=LinearHamiltonian.compile (k:=k) src dst out incoming r es
  change DefinitionalCNF.rename _ (TruthCNF.withOutput C.body C.output)=_
  rw [GlobalParityTruthClauses.original,source]
  have h:C.output.val=0:=rfl
  rw [GlobalParityTruthClauses.previous,h,Nat.sub_zero]
#print axioms source
#print axioms formula
end Paper7.GlobalParityVerifierFile
