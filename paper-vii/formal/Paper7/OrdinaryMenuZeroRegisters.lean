import Paper7.WordMultiTapeSequential

/-! Reset every register after the caller prefix. The value at each
physical ordinal is independent of the grouping of the cleared tail. -/
namespace Paper7.WordSimulation.MultiTape.Sequential

theorem clear_register {q r:ℕ} (a:Fin q→Bool) (i:Fin (q+r+1)):
    registers false a (fun _:Fin r=>false) i=if h:i.val<q then a ⟨i.val,h⟩ else false:=by
  by_cases h:i.val<q
  · rw [dif_pos h]
    let j:Fin q:=⟨i.val,h⟩
    have at_:leftRef (r:=r) j=i:=Fin.ext rfl
    exact (congrArg (registers false a (fun _:Fin r=>false)) at_).symm.trans (registers_left ..)
  · rw [dif_neg h]
    by_cases final:i.val=q+r
    · have at_:Fin.last (q+r)=i:=Fin.ext final.symm
      exact (congrArg (registers false a (fun _:Fin r=>false)) at_).symm.trans (registers_flag ..)
    · have bound:=i.isLt
      let j:Fin r:=⟨i.val-q,by omega⟩
      have at_:rightRef (q:=q) j=i:=by apply Fin.ext;change q+(i.val-q)=i.val;omega
      exact (congrArg (registers false a (fun _:Fin r=>false)) at_).symm.trans (registers_right ..)

theorem clear_nested {q r s:ℕ} (a:Fin q→Bool) (i:Fin (q+r+1+s+1)):
    registers false (registers false a (fun _:Fin r=>false)) (fun _:Fin s=>false) i=
      if h:i.val<q then a ⟨i.val,h⟩ else false:=by
  by_cases fit:i.val<q+r+1
  · rw [clear_register,dif_pos fit,clear_register]
  · rw [clear_register,dif_neg fit,dif_neg (by omega:¬i.val<q)]
end Paper7.WordSimulation.MultiTape.Sequential
#print axioms Paper7.WordSimulation.MultiTape.Sequential.clear_nested
