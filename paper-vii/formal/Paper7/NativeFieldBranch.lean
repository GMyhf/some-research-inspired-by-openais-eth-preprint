import Paper7.NativeFamilyMemory
import Paper7.NativePublicEquality

/-! Execute a fixed program exactly when an actual binary source
field equals a public loop index. The comparison's work memory is
disjoint from the entire program state. -/
namespace Paper7.NativeFieldBranch
open NativeBinary NativeFamilyBounds WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  CircuitLanguages.Preparation

def code (F:Family k) (s n a b:Term k):Family k:=
  .seq (NativePublicEquality.code s n a b)
    (NativeFamilyGuard.template F (NativePublicEquality.flag s n b))

theorem value (F:Family k) (s n a b:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (fits:a.eval v+s.eval v+1≤b.eval v+1) (inside:Inside (b.eval v+1) (F.rows v)):
    let out:=rows 0 m ((code F s n a b).rows v)
    ∀j:ℕ,j≤b.eval v → out j=
      if view m (a.eval v) (s.eval v+1)=(BitStream.low (s.eval v+1) (n.eval v) []).reverse
      then rows 0 m (F.rows v) j else m j:=by
  let mid:=rows 0 m ((NativePublicEquality.code s n a b).rows v)
  let flag:=NativePublicEquality.flag s n b
  have checked:=NativePublicEquality.value s n a b v m fits
  have space:=ResidueDigits.space s n b v
  have capbound:b.eval v<(NativeFamilyGuard.ceiling F flag).eval v:=by
    simp only [NativeFamilyGuard.ceiling,Term.plus,Term.eval,Bin.eval,fee_term]
    have flagval:flag.eval v=(ResidueDigits.limit s n b).eval v+(s.eval v+1):=rfl
    rw [flagval]
    omega
  have equivalent:=NativeFamilyMemory.congr_below (b.eval v+1) (F.rows v) mid m inside
    (fun j hj=>checked.2 j (by omega))
  dsimp only
  intro j hj
  simp only [code,Family.rows,rows_append]
  have executed:=NativeFamilyGuard.executed F flag v mid j (by omega)
  have chosen_:mid (flag.eval v)=
      decide (view m (a.eval v) (s.eval v+1)=(BitStream.low (s.eval v+1) (n.eval v) []).reverse):=checked.1
  have kept:mid j=m j:=checked.2 j hj
  rw [chosen_,equivalent j (by omega),kept] at executed
  simpa only [decide_eq_true_eq] using executed

#print axioms value
end Paper7.NativeFieldBranch
