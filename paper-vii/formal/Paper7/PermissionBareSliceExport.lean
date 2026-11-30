import Paper7.PermissionBareSliceFile

/-! Standardly serialize an arbitrary genuine computed slice of the
postprocessed signed CNF. The exported file has the proved dynamic
length, not the polynomial workspace ceiling. -/
namespace Paper7.PermissionBareSliceFile
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Flat Interpreter
open DefinitionalCNF PermissionIndexedFile PermissionBareLayoutContinuation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem file (P:Family 7) (s n:Term 7):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
    PrintsWithin D o f (fun l=>A*(l+1)^e) ∧ ∀(x:ℕ) (F:CNF (Fin x)),x≤(write F).length →
      let v:=env F;let m:=rows 0 (PermissionBareLayoutFile.bank F) (P.rows v)
      Fields.bits (f (Fields.word (write F)))=view m (s.eval v) (n.eval v):=by
  let A:=bare P s n;let sel:=NativeMeasuredSlice.selection (count n) (bound s n)
  obtain ⟨C,e,run⟩:=FamilyFile.files A sel
  refine ⟨FamilyFile.transducer A sel,FamilyFile.output A sel,fun x=>Fields.word (FamilyFile.original A sel x),C,e,run,?_⟩
  intro x F small;dsimp only
  let v:=env F;let v₁:Fin 1→ℕ:=fun _=>(write F).length;let src:=s.eval v;let len:=n.eval v
  let b:=(bound s n).eval v₁;let cap:=(count n).eval v₁
  let out:=rows 0 (memory (write F)) (A.rows v₁);let mid:=rows 0 (PermissionBareLayoutFile.bank F) (P.rows v)
  let tmp:=rows 0 (PermissionBareLayoutFile.bank F) ((phase P s n).rows v)
  have l:len≤cap:=PermissionBareLayoutFile.enough F small n
  have srcBound:src+len≤b:=by
    have h:=PermissionBareLayoutFile.enough F small (s.plus n)
    change src+len≤(PermissionBareLayoutFile.budget (s.plus n)).eval v₁ at h
    exact h.trans (Nat.le_succ _)
  obtain ⟨flag,y⟩:=NativeMeasuredSlice.written s n (liftLen (count n)) (liftLen (bound s n)) v mid
    (by rw [lifted];exact srcBound)
  rw [lifted,lifted] at flag y
  have ff (i:ℕ) (hi:i<cap):tmp (b+i:ℕ)=decide (i<len):=by
    change rows 0 _ (P.rows v++_) _=_
    rw [rows_append];exact flag i hi
  have segment:view tmp (b+cap) len=view mid src len:=by
    change view (rows 0 _ (P.rows v++_)) _ _=_;rw [rows_append];exact y
  have known:agree (b+(cap+cap)) out tmp:=raw F small P s n
  rw [Fields.bits_word,FamilyFile.original,Fields.bits_word]
  change Guarded.fields out 0 (sel.pairs v₁)=_
  have flags (i:ℕ) (small_:i<cap):out (b+i:ℕ)=decide (i<len):=
    (known _ (by omega)).trans (ff i small_)
  rw [NativeMeasuredSlice.readout _ _ _ out len l flags]
  apply Eq.trans _ segment
  apply view_congr;intro i hi
  exact known (b+cap+i) (by omega)

end Paper7.PermissionBareSliceFile
#print axioms Paper7.PermissionBareSliceFile.file
