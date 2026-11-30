import Paper7.AlgebraPermissionRightDepthPrepare
import Paper7.NativeMeasuredSliceFields

/-! Return a computed right-endpoint slice after reading the exact original schedule depth from a single bare indexed
CNF. The transducer writes only the active compact fields even though
the uniformly bounded work tape and address scan may be longer. -/
namespace Paper7.PermissionRightDepthSlice
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativeBinary BooleanTree
open PermissionRightDepthPrepare
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages DefinitionalCNF PermissionIndexedFile PermissionRightBareParameters

def end_ (s n:Term 7):Term 1:=(budget7 (s.plus n)).plus (.constant 1)
def keep (s n:Term 7):Term 1:=(end_ s n).plus ((budget7 n).plus (budget7 n))
def phase (P:Family 7) (s n:Term 7):Family 7:=
  .seq P (NativeMeasuredSlice.emit s n (lift7 (budget7 n)) (lift7 (end_ s n)))

theorem ordinary (P:Family 7) (s n:Term 7):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    PrintsWithin D o f (fun l=>A*(l+1)^e) ∧ ∀(x:ℕ) (F:CNF (Fin x)),x≤(write F).length →
      let v:=full F;let m:=rows 0 (initial F) (P.rows v)
      Fields.bits (f (Fields.word (write F)))=view m (s.eval v) (n.eval v):=by
  let wide:=PermissionRightDepthPrepare.program (phase P s n) (lift6 (keep s n))
  let A:=bare wide (keep s n);let sel:=NativeMeasuredSlice.selection (budget7 n) (end_ s n)
  obtain ⟨C,e,run⟩:=FamilyFile.files A sel
  refine ⟨FamilyFile.transducer A sel,FamilyFile.output A sel,fun x=>Fields.word (FamilyFile.original A sel x),C,e,run,?_⟩
  intro x F small;dsimp only
  let v:=full F;let v₁:=one F;let src:=s.eval v;let len:=n.eval v
  let B:=(end_ s n).eval v₁;let cap:=(budget7 n).eval v₁
  let m:=memory (write F);let out:=rows 0 m (A.rows v₁);let mid:=rows 0 (initial F) (P.rows v);let tmp:=rows 0 (initial F) ((phase P s n).rows v)
  have l:len≤cap:=enough7 F small n
  have srcBound:src+len≤B:=(enough7 F small (s.plus n)).trans (Nat.le_succ _)
  obtain ⟨active_,payload⟩:=NativeMeasuredSlice.written s n (lift7 (budget7 n)) (lift7 (end_ s n)) v mid
    (by rw [lifted7];exact srcBound)
  rw [lifted7,lifted7] at active_ payload
  have flag (i:ℕ) (hi:i<cap):tmp (B+i:ℕ)=decide (i<len):=by
    change rows 0 (initial F) (P.rows v++_) _=_
    rw [rows_append];exact active_ i hi
  have data_:view tmp (B+cap) len=view mid src len:=by
    change view (rows 0 (initial F) (P.rows v++_)) _ _=_;rw [rows_append];exact payload
  have bare_:=raw F small wide (keep s n)
  have selected_:=PermissionRightDepthPrepare.selected F (phase P s n) (lift6 (keep s n))
  rw [lifted] at selected_
  have known:agree (B+(cap+cap)) out tmp:=fun i hi=>(bare_ i hi).trans (selected_ i (hi.trans (Nat.lt_succ_self _)))
  rw [Fields.bits_word,FamilyFile.original,Fields.bits_word]
  change Guarded.fields out 0 (sel.pairs v₁)=_
  have final_ (i:ℕ) (hi:i<cap):out (B+i:ℕ)=decide (i<len):=(known _ (by omega)).trans (flag i hi)
  rw [NativeMeasuredSlice.readout _ _ _ out len l final_]
  apply Eq.trans _ data_;apply view_congr;intro i hi;exact known _ (by omega)

#print axioms ordinary
end Paper7.PermissionRightDepthSlice
