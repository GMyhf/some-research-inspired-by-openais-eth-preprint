import Paper7.DNNFOriginalPublicFileGrid
import Paper7.DNNFOriginalPublicFilePositions
import Paper7.CircuitLanguageFamilyFilePublic

/-! The ordinary guarded file writer sees actual active/data addresses
in the computed bank. Its emitted file uses precisely the original
codec, including occupied output positions containing a zero bit. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Paper7.CircuitLanguages.Preparation

def outputSelection (p : Ports (Term d)) (c : Term d):FamilyFile.Selection d:=
  let grid:=fileGrid p c
  let active:=grid.base.up.plus ((Term.var (Fin.last d)).times (.constant 2))
  ⟨grid.times.times grid.levels,active,active.plus (.constant 1)⟩

theorem guarded_values (mem : ℤ→Bool) (ps : List (ℕ×ℕ)):
    Guarded.fields mem 0 ps=(ps.map (fun u=>(mem u.1,mem u.2))).filterMap select:=by
  induction ps with
  | nil=>rfl
  | cons u us ih=>simp only [Guarded.fields,List.map_cons,List.filterMap_cons,zero_add,ih,select];split <;> rfl

theorem selected_file {p : Ports (Term d)} {v : Fin d→ℕ} {c av : Term d} {D : DAG (V⊕W) g}
    {e : V≃Fin m} {f : W≃Fin n} (X:Partition (p.values v) (c.eval v) m mode (joined e f) D old)
    (aw:av.eval v=addressWidth m):
    FamilyFile.result (writeSlots p c av) (outputSelection p c) v old=
      (OrdinaryFile.file ((address m).via e)).bits ⟨g,OrdinaryFile.Writer.selected mode D⟩:=by
  let K:=p.bound.eval v
  let b:=(cutLimit p c).eval v
  let out:=rows 0 old ((writeSlots p c av).rows v)
  let S:=OrdinaryFile.Writer.selected mode D
  have small:g<K:=X.size
  have nameWidth:addressWidth m≤K:=by
    have mono:=width_mono (Nat.le_add_right m n)
    have ra:p.a.eval v=addressWidth (m+n):=X.arity
    have lt_:p.a.eval v<K:=X.nameWidth
    rw [ra] at lt_
    exact mono.trans lt_.le
  rw [FamilyFile.result,guarded_values,←codec K e S small nameWidth]
  apply congrArg (List.filterMap select)
  rw [FamilyFile.Selection.pairs,List.map_map]
  have ht:((fileGrid p c).times.times (fileGrid p c).levels).eval v=(g+2)*(6*K):=by
    rw [Term.times_value];congr 1
    · exact congrArg (·+2) (total_count X.toGateMemory)
  rw [show (outputSelection p c).count.eval v=_ from ht,tiles,List.map_flatMap,packetFile]
  apply List.flatMap_congr;intro i hi
  rw [List.map_map,←slots_row]
  apply List.map_congr_left;intro h hh
  have iok:=List.mem_range.mp hi
  have hok:=List.mem_range.mp hh
  have cells:=(grid_writes X aw).1 i iok h hok
  have add_ (j : ℕ):Cuboid.index b (6*K) 2 i h j=b+(i*(6*K)+h)*2+j:=by unfold Cuboid.index;ring
  have a:=cells 0 (by decide);have z:=cells 1 (by decide)
  rw [add_ 0,Nat.add_zero] at a;rw [add_ 1] at z
  have base_ (q : ℕ):(outputSelection p c).active.eval (extend v q)=b+q*2:=by
    change (cutLimit p c).up.eval (extend v q)+((Term.var (Fin.last d)).times (.constant 2)).eval (extend v q)=_
    simp only [Term.lifted,Term.times_value,Term.eval,extend,Fin.lastCases_last];rfl
  have val_ (q : ℕ):(outputSelection p c).value.eval (extend v q)=b+q*2+1:=congrArg (·+1) (base_ q)
  change (out ((outputSelection p c).active.eval _),out ((outputSelection p c).value.eval _))=_
  rw [base_,val_]
  exact Prod.ext a z

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.selected_file
