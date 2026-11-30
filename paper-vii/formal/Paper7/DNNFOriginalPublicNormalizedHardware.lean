import Paper7.DNNFOriginalPublicOriginBank
import Paper7.DNNFOriginalPublicOriginUniform

/-! A single original file supplies every normalized descriptor. The
machine physically materializes all four tag tracks, both bag ordinal
tracks and the intermediate slot track in compressed row order. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open OrdinarySource DefinitionalCNF WordSimulation.MultiTape CounterCode.Stmt.Emitter SourceTape SourceTape.BagSource

def slot : Pin→Fin 7
  | .tag .leaf=>0 | .tag .edge=>1 | .tag .lift=>2 | .tag .join=>3 | .child=>4 | .parent=>5 | .slot=>6

theorem channel_slot (p : Pin) : channel (slot p)=p:=by cases p with | tag k=>cases k <;> rfl | _=>rfl

theorem row_bound (s : Shape V) (w : ℕ) : (generate w (postorder s)).length≤rowCount (postorder s).length w:=by
  let xs:=postorder s
  have interior_:=size_to w xs ⟨0,[]⟩ (legal_tree s 0 [])
  have tail_:generate w xs=(scan w xs ⟨0,[]⟩).1++bridge w 0 none:=by dsimp [xs];rw [generated,from_postorder]
  change (generate w xs).length≤rowCount xs.length w
  rw [tail_,List.length_append,interior_,bridge_size]
  have more:=Nat.mul_le_mul_right (w+1) (List.count_le_length (a:=true) (l:=xs))
  unfold rowCount;rw [Nat.succ_mul];nlinarith

def descriptors : Family 3:=fullProgram zero (.var 1) (.var 1) (.var 2)

theorem original : ∃C e : ℕ,∀{m : ℕ} (s : Shape (Fin m)) (cnf : CNF (Fin m)) (w : ℕ),
    let xs:=postorder s
    let raw:=PrefixFile.envelope s cnf w
    ∃t,t≤C*(OriginExecution.size s cnf w+1)^e ∧ OriginExecution.ended descriptors raw t ∧
      ∀i<(generate w xs).length,∀pin : Pin,∀j<rowWidth xs.length w,
        OriginExecution.measuredOutput descriptors raw t (address xs.length xs.length w i (slot pin) j)=
        read pin j ((generate w xs)[i]?):=by
  obtain ⟨C,e,poly⟩:=OriginExecution.raw_family descriptors
  refine ⟨C,e,?_⟩;intro m s cnf w
  let xs:=postorder s
  let v:=OriginExecution.dims xs.length w
  let old:=Streaming.sym false xs
  obtain ⟨t,ht,mem,halt⟩:=poly s cnf w
  refine ⟨t,ht,halt,?_⟩;intro i hi pin j hj
  apply (mem _).trans
  have seed (k : ℕ) (_ : k<xs.length) : old ((0+k:ℕ):ℤ)=source xs k:=by simp [old,Streaming.sym,source]
  have real:=full (d:=3) zero (.var 1) (.var 1) (.var 2) v old s rfl (by change 0+xs.length≤xs.length;omega) seed
  have at_:=real i (hi.trans_le (row_bound s w)) (slot pin).val (slot pin).isLt j hj
  rw [channel_slot] at at_;exact at_

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand.original
