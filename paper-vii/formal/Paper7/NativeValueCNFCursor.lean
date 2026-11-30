import Paper7.NativeValueCNFHeader
import Paper7.AlgebraPermissionExposedCursorRun
import Paper7.AlgebraPermissionExposedSliceFile

/-! Extract coordinates of all original width-three clauses from the bare
compact file, leaving declared variable names binary even on sparse inputs. -/
noncomputable section
namespace Paper7.NativeValueOracle.CNFPad
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform Numbers CircuitEncoding.Code
  PermissionExposedInputFile PermissionExposedInputCursor WordSimulation.MultiTape BooleanTree
  CounterCode.Stmt.Emitter Interpreter Flat NativeDfsLeaf
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1200000

abbrev Row:=(p:Job)×Fin p.m
def source (r:Row):Files.Word:=pair (raw r.1) (tally r.2.val)
def Row.at_ (r:Row):ℕ:=start r.1.F r.2.val
def Row.length (r:Row):ℕ:=r.1.F[r.2].length
def Row.tail_ (r:Row):Files.Word:=PermissionIndexedFile.literals r.1.b r.1.F[r.2]++
  PermissionIndexedFile.clauses r.1.b (r.1.F.drop (r.2.val+1))
def Row.before (r:Row):Files.Word:=header r.1.n r.1.m r.1.b++PermissionIndexedFile.clauses r.1.b (r.1.F.take r.2.val)

theorem Row.parts (r:Row):raw r.1=r.before++(CircuitLanguages.Fields.unary r.length++r.tail_) ∧ r.before.length=r.at_:=by
  let B:=r.1.b
  have eq:r.1.F=r.1.F.take r.2.val++r.1.F[r.2]::r.1.F.drop (r.2.val+1):=by
    simp only [Fin.getElem_fin,←List.drop_eq_getElem_cons r.2.isLt,List.take_append_drop]
  have old:raw r.1=header r.1.n r.1.m B++PermissionIndexedFile.clauses B r.1.F:=by simp [raw,PermissionIndexedFile.write,header,B,Job.b,Job.m,List.append_assoc]
  rw [old,rows_eq]
  constructor
  · rw [show r.1.F.flatMap (row B)=(r.1.F.take r.2.val++r.1.F[r.2]::r.1.F.drop (r.2.val+1)).flatMap (row B) from congrArg _ eq]
    simp only [Row.before,Row.length,Row.tail_,rows_eq,List.flatMap_append,List.flatMap_cons,List.append_assoc,
      row,PermissionFileAddress.row,CircuitLanguages.Fields.unary,B]
  · simp only [Row.before,Row.at_,start,header_len,List.length_append,Job.b,Job.m]

theorem Row.in_file (r:Row):r.at_≤(raw r.1).length:=by
  have h:=room r.1.F r.2
  change start r.1.F r.2.val≤(PermissionIndexedFile.write r.1.F).length;omega

abbrev Cell:=(r:Row)×Fin ((raw r.1).length+1)
def cell (z:Cell):Files.Word:=pair (source z.1) (tally z.2.val)
private def params (z:Cell):Fin 5→ℕ:=![z.1.1.b,z.1.1.m,(raw z.1.1).length,z.1.2.val,z.2.val]
private def project_:Fin 3→Term 5:=![.var 0,.var 1,.var 2]
private def prep:Family 5:=Family.Window.place PermissionExposedCursorRun.family project_ (.constant 0)
private def target:Term 5:=loc (.var 2) (.var 3) (.var 4)

theorem cell_file:Prints cell (fun z=>[decide (z.2.val=z.1.at_)]):=by
  let a:=copy cell
  have pre:Prints cell (fun z=>raw z.1.1):=a.first.first
  have dims (j:Fin 5):Prints cell (fun z=>tally (params z j)):=by
    fin_cases j
    · exact pre.then_ (width_file.reindex (fun z:Cell=>z.1.1))
    · exact pre.then_ (count_file.reindex (fun z:Cell=>z.1.1))
    · exact pre.length_
    · exact a.first.second
    · exact a.second
  obtain ⟨D,o,f,C,d,clk,got⟩:=PermissionExposedSliceFile.ordinary prep (by decide) target (.constant 1)
  apply (frame cell (by decide:5≤252) params (fun z=>raw z.1.1) dims pre).raw clk
  intro z
  apply (got (params z) (raw z.1.1)).trans
  let p:=z.1.1
  let v:Fin 3→ℕ:=![p.b,p.m,(raw p).length]
  let m:=memory (raw p)
  have vs:Family.Window.args project_ (params z)=v:=by funext j;fin_cases j <;>rfl
  have same:Corresponds (fun i:ℕ=>0+i) m m:=by intro i;change m (0+i:ℕ)=m i;rw [Nat.zero_add]
  let offset:=site (raw p).length z.1.2.val z.2.val
  have pos:target.eval (params z)=offset:=by rw [target,loc,Cuboid.operand_value];rfl
  have mapped:rows 0 m (prep.rows (params z)) offset=rows 0 m (PermissionExposedCursorRun.family.rows v) offset:=by
    simpa only [vs,Term.eval,Nat.zero_add] using
      (Family.Window.run_exact PermissionExposedCursorRun.family project_ (.constant 0) (params z) m m same).1 offset
  have read:rows 0 m (PermissionExposedCursorRun.family.rows v) offset=decide (z.2.val=z.1.at_):=
    (PermissionExposedCursorRun.computed p.F p.three v ⟨rfl,rfl,rfl⟩).1 z.1.2.val z.1.2.isLt.le z.2.val (Nat.le_of_lt_succ z.2.isLt)
  change [rows 0 m (prep.rows (params z)) (target.eval (params z):ℕ)]=_
  rw [pos,mapped,read]

theorem offset_file:Prints source (fun r=>tally r.at_):=by
  let count:=fun r:Row=>(raw r.1).length+1
  let value:=fun (r:Row) (j:Fin (count r))=>if j.val=r.at_ then j.val else 0
  have count_:Prints source (fun r=>tally (count r)):=(copy source).first.length_.successor
  have entry:Prints cell (fun z=>tally (value z.1 z.2)):=by
    apply (MaskFile.choose cell_file (copy cell).second (constant cell [])).congr
    intro z;by_cases eq:z.2.val=z.1.at_ <;>simp only [value,eq,decide_true,decide_false,if_true,if_false,Bool.false_eq_true,tally,List.replicate_zero]
  apply (ChoiceGrid.sum_file value count_ entry).congr
  intro r;apply congrArg tally
  let hit:Fin (count r):=⟨r.at_,Nat.lt_succ_of_le r.in_file⟩
  have same (i:Fin (count r)):i.val=r.at_ ↔ i=hit:=⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  simp only [value,same,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem suffix_file:Prints source (fun r=>CircuitLanguages.Fields.unary r.length++r.tail_):=by
  let rest:=fun r:Row=>CircuitLanguages.Fields.unary r.length++r.tail_
  have full:Prints source (fun r=>r.before++rest r):=(copy source).first.congr (fun r=>r.parts.1)
  exact (offset_file.both full).then_ ((splitAt_ Row.before rest (fun r=>tally r.at_)
    (fun r=>by simp only [tally,List.length_replicate];exact r.parts.2.symm)).second)

theorem arity_file:Prints source (fun r=>tally r.length):=suffix_file.then_ (unaryHead Row.length Row.tail_)
theorem literals_file:Prints source Row.tail_:=suffix_file.then_ (unaryTail Row.length Row.tail_)

end Paper7.NativeValueOracle.CNFPad
#print axioms Paper7.NativeValueOracle.CNFPad.cell_file
#print axioms Paper7.NativeValueOracle.CNFPad.offset_file
#print axioms Paper7.NativeValueOracle.CNFPad.arity_file
