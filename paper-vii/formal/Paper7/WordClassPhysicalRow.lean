import Paper7.WordClassPhysicalRowFields

noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

namespace Call

theorem fixed (o:Opcode) : Prints source (answer o) := by
  let z:=fields
  have X:=asBits z.L
  have Y:=asBits z.R
  cases o with
  | copy=>exact z.L
  | truth=>
    apply (table_bit z.table z.a z.b).congr
    intro c
    change [_]=List.ofFn (fun _:Fin 1=>_)
    rw [List.ofFn_succ];rfl
  | literal=>
    let S:=indexed source w
    have read_:=at_bit ((copy S).first.then_ (z.table.reindex Sigma.fst)) (copy S).second
    apply (vector source w (fun c i=>c.row.literal[i.val]?.getD false) z.width read_).congr
    intro c;simp [answer,rowValue];rfl
  | add=>exact (binary_ring source w _ _ .add X Y).congr (fun c=>bits_list _)
  | sub=>exact (binary_ring source w _ _ .sub X Y).congr (fun c=>bits_list _)
  | mul=>exact (binary_ring source w _ _ .mul X Y).congr (fun c=>bits_list _)
  | compare=>
    apply (before X Y).congr
    intro c;change [_]=List.ofFn (fun _:Fin 1=>_);rw [List.ofFn_succ];rfl
  | resize=>exact (resize X z.target).congr (fun c=>bits_list _)
  | inverse=>exact (newton_file X (logarithm z.width)).congr (fun c=>bits_list _)
  | divide=>exact division_file z.width z.L z.R

theorem run : Prints source (fun c=>answer (tag c.row.opcode) c) :=
  dispatch (fun c=>tag c.row.opcode) answer fields.op fixed

end Call

def values (a:Values) := List.ofFn (fun i:Fin a.slots=>a.data[i])

theorem joined (c:Call) : values c.state++Call.answer (tag c.row.opcode) c=values (executeRow c.P c.state c.row) := by
  simp only [values,executeRow,List.ofFn_add]
  apply congrArg₂ List.append
  · apply congrArg List.ofFn
    funext j
    simp only [Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta]
    exact (@Fin.addCases_left c.state.slots (arity (tag c.row.opcode) c.w c.k) (fun _=>Bool) c.bank (rowValue c.P c.state.nonempty c.row (tag c.row.opcode) c.bank) j).symm
  · apply congrArg List.ofFn
    funext j
    simp only [Fin.getElem_fin,Vector.getElem_ofFn,Fin.eta]
    rw [Fin.addCases_right];rfl

theorem pushed : Prints Call.source (fun c=>values (executeRow c.P c.state c.row)) :=
  ((copy Call.source).second.append Call.run).congr joined

end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.Call.run
#print axioms Paper7.WordClass.Physical.pushed
