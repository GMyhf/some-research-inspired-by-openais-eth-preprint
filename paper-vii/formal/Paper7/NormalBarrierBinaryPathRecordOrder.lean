import Paper7.NormalBarrierBinaryPathWires
/-! The compact geometry file visits old wires, both kinds of taps,
and consecutive state bundles. Each enumerated link emits its two
half-edge records consecutively, in historical original-graph order. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Geometry
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativePhysicalSlots.File
open NativeGraphTrial NativeMoment CircuitEncoding.Code StatePath BitPath
open scoped Classical
def row (p:Job) (e:Wire p.a) (side:Bool):Word:=
  field (Vertices p.a).size (vertex p.a (BitPath.endpoint p.q.host e side)).val++
    (field (Links p.a).size (wire p.a e).val++[false,false])
def bothRows (p:Job) (e:Wire p.a):=row p e false++row p e true
def foreach {X:Type} {m:ℕ} (f:Fin m→List X):=List.flatten (List.ofFn f)
theorem collect_order {X:Type} {m:ℕ} (f:Fin m→List X):foreach f=(List.finRange m).flatMap f:=by
  rw [foreach,List.ofFn_eq_map,List.flatMap_def]
theorem sum_order {A B X:Type} {a b:ℕ} (v:A≃Fin a) (u:B≃Fin b) (f:A⊕B→List X):
    foreach (fun i=>f ((sumIds v u).symm i))=
      foreach (fun i=>f (.inl (v.symm i)))++foreach (fun i=>f (.inr (u.symm i))):=by
  have castAdd (i:Fin a) (h:a≤a+b):Fin.castLE h i=Fin.castAdd b i:=rfl
  simp only [foreach,List.ofFn_add,castAdd,List.flatten_append,sumIds,Equiv.symm_trans_apply,
    finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_symm,
    Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr]
theorem prod_order {A B X:Type} {a b:ℕ} (v:A≃Fin a) (u:B≃Fin b) (f:A×B→List X):
    foreach (fun i=>f ((pairs v u).symm i))=foreach (fun i=>foreach (fun j=>f (v.symm i,u.symm j))):=by
  rw [foreach,List.ofFn_mul]
  change List.flatten (List.flatten _)=List.flatten (List.ofFn _)
  rw [List.flatten_flatten]
  apply congrArg List.flatten;rw [List.map_ofFn];apply congrArg List.ofFn;funext i
  apply congrArg List.flatten;apply congrArg List.ofFn;funext j
  have code (h:i.val*b+j.val<a*b):(⟨i.val*b+j.val,h⟩:Fin (a*b))=finProdFinEquiv (i,j):=by
    apply Fin.ext;change i.val*b+j.val=j.val+b*i.val;ring
  simp only [pairs,Equiv.symm_trans_apply,code,Equiv.symm_apply_apply];rfl
theorem bool_order {X:Type} (f:Bool→List X):foreach (fun i=>f (bools.symm i))=f false++f true:=by
  simp [foreach,List.ofFn_succ,List.ofFn_zero,bools]
def emitted (p:Job):Word:=
  foreach (fun e:Fin p.a.graph.E=>bothRows p (BitPath.old e))++
    (foreach (fun i:Fin p.a.width=>bothRows p (BitPath.stub i))++
      (foreach (fun i:Fin p.a.width=>bothRows p (BitPath.copy i))++
        foreach (fun j:Fin (Blocks p.a+1)=>foreach (fun h:Fin (Width p.a)=>bothRows p (BitPath.bundle j h)))))
theorem numbered (p:Job) (desc:Word):(p.original desc).graph.raw=emitted p:=by
  let g:=p.original desc
  change NativeMoment.blocks (Links p.a*2) (edgeRow (endpoints g.x g.y) g.Y g.X)=_
  unfold NativeMoment.blocks
  rw [←List.map_coe_finRange,List.flatMap_map,←collect_order]
  have h (i:Fin (Links p.a*2)):edgeRow (endpoints g.x g.y) g.Y g.X i.val=
      row p ((half p.a).symm i).1 ((half p.a).symm i).2:=by
    have inside:i.val<g.E:=i.isLt
    unfold edgeRow edgeIndex bitAt;simp only [dif_pos inside,Bool.false_eq_true,if_false,if_true];rfl
  simp_rw [h]
  rw [half,prod_order (wire p.a) bools (fun e=>row p e.1 e.2)]
  simp_rw [bool_order]
  change foreach (fun i=>bothRows p ((wire p.a).symm i))=_
  unfold wire
  rw [sum_order, sum_order _ _ (fun e=>bothRows p (.inr e)),
    sum_order _ _ (fun e=>bothRows p (.inr (.inr e))),
    prod_order _ _ (fun e=>bothRows p (.inr (.inr (.inr e))))];rfl
end Paper7.NormalBarrier.BinaryPath.Geometry
#print axioms Paper7.NormalBarrier.BinaryPath.Geometry.numbered
