import Paper7.NativeDfsControlSlice
import Paper7.CircuitLanguageResidueReadback

/-! The interpreter returns exactly on the original machine's absent
transition, including immediate halt and arbitrary saved tape heads. -/
namespace Paper7.NativeDfsControl.Slice
open WordSimulation.MultiTape UniformTableau BooleanTree CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages.Preparation NativeBinary

def stop (M:Machine q k B) (a W:Term h):Formula h:=
  let e:=queryCode q k B;let inp:=reading q k B a W
  Formula.oneOf (((List.finRange (2^(q+k*B))).filter (fun row=>M.table[row].isNone)).map
    (fun j=>Formula.rowTest (inp ∘ e.symm) (decodeKey j ∘ e.symm)))

theorem stop_value (M:Machine q k B) (a W:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (o:ℤ) (C:Config q k B)
    (old:content (a.eval v) (W.eval v) m o C) (vis:Visible o (W.eval v) C):
    (stop M a W).value v m = M.table[code (read C)].isNone:=by
  apply Bool.eq_iff_iff.mpr
  simp only [stop,Formula.one_value,List.any_eq_true,List.mem_map,List.mem_filter,List.mem_finRange,true_and]
  constructor
  · rintro ⟨_,⟨j,active,rfl⟩,good⟩
    have eq_:read C=decodeKey j:=by
      funext z
      have p:=(Formula.row_test _ _ _ _).mp good ((queryCode q k B) z)
      simpa only [Function.comp_apply,Equiv.symm_apply_apply,read_value q k B a W v m o C old vis] using p
    rw [eq_,Formula.code_decode];exact active
  · intro active;refine ⟨_,⟨code (read C),active,rfl⟩,?_⟩
    apply (Formula.row_test ..).mpr;intro j
    simp only [Function.comp_apply,decode_code,read_value q k B a W v m o C old vis]

theorem stop_safe (M:Machine q k B) (a W:Term h) (v:Fin h→ℕ):(stop M a W).safe v (a.eval v+count q k B (W.eval v)):=by
  apply (Formula.one_safe ..).mpr;intro f member
  rcases List.mem_map.mp member with ⟨_,_,rfl⟩
  apply (Formula.all_safe ..).mpr;intro f member
  rcases List.mem_map.mp member with ⟨i,_,rfl⟩
  unfold Formula.same;split
  · exact read_safe q k B a W v _
  · exact ⟨read_safe q k B a W v _,trivial⟩

def resultFlag (q k B:ℕ) (a W:Term h):Term h:=a.plus (cellCount q k B W)
def detect (M:Machine q k B) (a W dst:Term h):Family h:=
  let f:=resultFlag q k B a W
  .seq ((stop M a W).source f) (gateTemplate f f dst (fun x _=>x))

theorem detected (M:Machine q k B) (a W dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (o:ℤ) (C:Config q k B)
    (old:content (a.eval v) (W.eval v) m o C) (vis:Visible o (W.eval v) C):
    let out:=rows 0 m ((detect M a W dst).rows v)
    out (dst.eval v)=M.table[code (read C)].isNone ∧
      ∀j:ℕ,j<a.eval v+count q k B (W.eval v) → j≠dst.eval v → out j=m j:=by
  let f:=resultFlag q k B a W;let U:=a.eval v+count q k B (W.eval v)
  have at_:f.eval v=U:=by simp only [f,resultFlag,Term.plus,Term.eval,Bin.eval,cell_count,U]
  have write:=ResidueVerdict.formula U (stop M a W) f v m (stop_safe M a W v) at_.symm.le m (fun _ _=>rfl)
  let s:=rows 0 m (((stop M a W).source f).rows v)
  have hit:s (f.eval v)=M.table[code (read C)].isNone:=write.1.trans (stop_value M a W v m o C old vis)
  have each (j:ℕ):rows 0 s ((gateTemplate f f dst (fun x _=>x)).rows v) j=
      if j=dst.eval v then s (f.eval v) else s j:=by
    change writeRow 0 s (gate (f.eval v) (f.eval v) (dst.eval v) (fun x _=>x)) j=_
    rw [gate_value];simp only [Nat.cast_inj]
  simp only [detect,Family.rows,rows_append]
  refine ⟨(each _).trans (by rw [if_pos rfl];exact hit),?_⟩
  intro j hj neq
  exact (each j).trans ((if_neg neq).trans (write.2 j (at_.symm ▸ hj)))
end Paper7.NativeDfsControl.Slice
#print axioms Paper7.NativeDfsControl.Slice.detected
