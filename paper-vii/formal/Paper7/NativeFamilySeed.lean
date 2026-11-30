import Paper7.WordMultiTapeUniformFamily

/-! Complete physical initial-state formulas for a uniform row family.
The actual parameters are unary words on spare tracks; scratch is blank;
only the designated data-track cell can depend on the private bit tape. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family
open RecordSource.Physical.Producer

theorem unary_tape (ns : Fin r→ℕ) (i : Fin (r+1)) (z : ℤ) (j : Fin 8) :
    (UnaryLoader.raw (b:=7) ns).tape i z j=
      if h:i.val<r then if j=Fin.last 7 then UnaryLoader.bit (ns ⟨i.val,h⟩) z else false else false := by
  refine Fin.lastCases ?_ (fun a=>?_) i
  · simp only [UnaryLoader.raw,UnaryLoader.tapes,Fin.lastCases_last,Fin.val_last,lt_self_iff_false,↓reduceDIte]
  · simp only [UnaryLoader.raw,UnaryLoader.tapes,Fin.lastCases_castSucc,Fin.coe_castSucc,dif_pos a.isLt]
    refine Fin.lastCases ?_ (fun h=>?_) j
    · rw [Fin.lastCases_last,if_pos rfl]
    · have ne : h.castSucc≠Fin.last 7:=Fin.castSucc_ne_last h
      rw [Fin.lastCases_castSucc,if_neg ne]
      rfl

theorem boot_heads (F : Family k) (v : Fin k→ℕ) (m : ℤ→Bool) : (F.boot v m).head=fun _=>0 := by
  funext i
  simp only [boot,input,bootConfig,Sequential.leftState,WordSimulation.MultiTape.Placement.fill,front,Placement.Layout.prefix,
    UnaryLoader.input,UnaryLoader.raw,background]
  split <;> rfl

theorem boot_tape (F : Family k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (i : Fin (k+F.recordPrinter.scratch+5)) (z : ℤ) (j : Fin 8) :
    (F.boot v m).tape i z j=
      if h:i.val<k then if j=Fin.last 7 then UnaryLoader.bit (v ⟨i.val,h⟩) z else false
      else if i.val=k+F.recordPrinter.scratch+3 ∧ j=0 then m z else false := by
  simp only [boot,input,bootConfig,Sequential.leftState,WordSimulation.MultiTape.Placement.fill,front,Placement.Layout.prefix,
    allTracks,Placement.Layout.refl,UnaryLoader.input]
  by_cases producer : i.val<k+F.recordPrinter.scratch+1
  · simp only [dif_pos producer]
    rw [unary_tape]
    by_cases parameter : i.val<k
    · have counter : i.val<k+F.recordPrinter.scratch:=by omega
      simp only [dif_pos counter,rawValues,dif_pos parameter]
    · have notdata : ¬(i.val=k+F.recordPrinter.scratch+3 ∧ j=0):=by omega
      rw [dif_neg parameter,if_neg notdata]
      split
      · simp only [rawValues,dif_neg parameter,UnaryLoader.bit]
        simp
      · rfl
  · simp only [dif_neg producer,background]
    rw [dif_neg (by omega : ¬i.val<k)]

#print axioms boot_tape
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Family
