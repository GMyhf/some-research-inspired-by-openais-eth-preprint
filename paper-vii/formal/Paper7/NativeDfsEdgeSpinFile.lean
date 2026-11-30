import Paper7.NativeDfsEdgeSpinPatch
/-! Count the bytes of the actual graph file, infer its row width,
and return complete rewritten records, including the empty graph. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.SpinPatch
open NativeHermiteMachine.Mesh NativePhysicalSlots NativeMoment NativeBinary NativePhysicalSlots.Stream NativePhysicalSlots.File
open NativeDfsControl.Files WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem written (a:File):
    text_ (limit.eval a.dims) (memory a.data) (cap.eval a.dims) layout a.dims=a.out:=by
  classical
  let v:=a.dims;let U:=limit.eval v;let C:=cap.eval v;let m:=memory a.data
  let test_:Rel 3:=.pure_ (.eq (edges.up.times (index.plus (.constant 2))) rawSize.up)
  let body:=times edges.up (row index.up edges.up.up rawSize.up.up index)
  have U_:U=a.n+a.raw.length+1:=rfl
  have C_:C=a.raw.length+a.n+a.n:=rfl
  have data_:view m 0 a.data.length=a.data:=memory_view a.data
  have es (j:ℕ):edges.up.eval (extend v j)=a.n:=by rw [Term.lifted];rfl
  have loop (j:ℕ):text_ U m C body (extend v j)=(List.range a.n).flatMap (fun z=>text_ U m C (row index.up edges.up.up rawSize.up.up index) (extend (extend v j) z)):=by
    rw [show body=times edges.up _ from rfl,repeat_ _ _ _ _ _ _ (by rw [es];omega),es]
  by_cases zero:a.n=0
  · change (List.range U).flatMap (fun q=>if test_.holds (extend v q) m C then text_ U m C body (extend v q) else [])=a.out
    have empty:a.out=[]:=by simp only [File.out,zero,blocks,List.range_zero,List.flatMap_nil]
    rw [empty];apply List.flatMap_eq_nil_iff.mpr;intro j _;split
    · rw [loop,zero];rfl
    · rfl
  · have sz:=raw_size a
    have small:a.w+2≤a.raw.length:=sz ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero zero)
    have exact_ (j:ℕ) (_:j<U):test_.holds (extend v j) m C ↔ j=a.w:=by
      change (edges.up.times (index.plus (.constant 2))).eval (extend v j)=rawSize.up.eval (extend v j) ↔ _
      rw [Term.times_value,es,Term.lifted]
      change a.n*(index.eval (extend v j)+2)=a.raw.length↔_;rw [index_value,sz,Nat.mul_right_inj zero];omega
    change text_ U m C (select_ test_ body) v=a.out
    rw [selected_ _ _ _ _ _ _ _ (by omega:a.w<U) exact_,loop]
    apply List.flatMap_congr;intro i hi;let j:Fin a.n:=⟨i,List.mem_range.mp hi⟩
    exact record_ a j index.up edges.up.up rawSize.up.up index (extend (extend v a.w) i) U C m
      (by rw [Term.lifted,index_value]) (by rw [Term.lifted,es]) (by rw [Term.lifted,Term.lifted];rfl)
      (index_value ..) (by omega) C_.ge data_

theorem ordinary:Prints File.source File.out:=by
  let src:=copy File.source;have payload:=src.second.first.append src.second.second
  have frame_:Prints File.source (fun a=>Fields.bits (RawFamily.binarySource (by decide:2≤252) a.dims a.data)):=by
    apply NativeDfsControl.Files.frame _ _ _ _ _ payload;intro i;fin_cases i
    · exact src.first
    · exact src.second.first.length_
  obtain ⟨D,o,F,A,e,run_,printed⟩:=Stream.physical (by decide:2≤252) .empty layout limit cap
  apply frame_.raw run_;intro a
  exact (printed a.dims a.data (Nat.zero_lt_succ _)).trans (written a)

open NativeGraphTrial

def graph (x:Fin E→Fin V) (y:Fin E→Fin H) (oldY oldX Y X:Fin E→Bool):File where
  n:=E
  w:=V.size+H.size
  ptr:=fun i=>CircuitEncoding.Code.field V.size (edgeIndex (endpoints x y) false i)++CircuitEncoding.Code.field H.size (edgeIndex (endpoints x y) true i)
  widths i:=by rw [List.length_append,CircuitEncoding.Code.field_length,CircuitEncoding.Code.field_length]
  old:=fun i=>(bitAt oldY i,bitAt oldX i)
  Y:=Y
  X:=X

theorem graph_words (x:Fin E→Fin V) (y:Fin E→Fin H) (oldY oldX Y X:Fin E→Bool):
    let a:=graph x y oldY oldX Y X
    a.raw=rawEdges x y oldY oldX ∧ a.out=rawEdges x y Y X:=by
  constructor <;>apply blocks_ext <;>intro i _ <;>exact List.append_assoc ..
end Paper7.NativeDfsNetwork.SpinPatch
#print axioms Paper7.NativeDfsNetwork.SpinPatch.ordinary
#print axioms Paper7.NativeDfsNetwork.SpinPatch.graph_words
