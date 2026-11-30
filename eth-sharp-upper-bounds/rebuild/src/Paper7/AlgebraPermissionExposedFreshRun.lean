import Paper7.NativeBinaryMapDisjoint
import Paper7.WordMultiTapeCuboidReadOnly
import Paper7.NativeFamilyGuardTemplate
import Paper7.NativeBinaryMapTemplate
import Paper7.NativeBinaryBitwise
import Paper7.NativeBinaryMemory

/-! Execute a fixed source-reading family on reused RAM. Every
reachable work cell outside the supplied prefix is explicitly reset.
The result agrees, through the requested output boundary, with a
fresh ordinary run on exactly the given input bytes. -/
namespace Paper7.PermissionExposedFreshRun
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree

def capT (F:Family d) (len out:Term d):=NativeFamilyGuard.ceiling F (len.plus out)
def run (F:Family d) (len out:Term d):Family d:=
  .seq (zeroTemplate ((capT F len out).minus len) len) F

theorem same_rows {cap:ℕ} (rs:List Row) (H:Flat.Inside cap rs) (m a:ℤ→Bool) (same:agree cap m a):
    agree cap (rows 0 m rs) (rows 0 a rs):=by
  induction rs generalizing m a with
  | nil=>exact same
  | cons r rs ih=>
    exact ih (fun s hs=>H s (List.mem_cons_of_mem r hs)) _ _ (NativeFamilyGuard.write_agrees cap r m a (H r List.mem_cons_self) same)

theorem fresh (F:Family d) (len out:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (xs:List Bool)
    (size:len.eval v=xs.length) (input:agree xs.length m (memory xs)):
    agree (out.eval v) (rows 0 m ((run F len out).rows v)) (rows 0 (memory xs) (F.rows v)):=by
  let cap:=(capT F len out).eval v
  have min_:len.eval v+out.eval v<cap:=by
    change len.eval v+out.eval v<(NativeFamilyBounds.feeTerm _ _).eval v+(len.eval v+out.eval v+1);omega
  let fresh_:=rows 0 m (zeroRows (cap-len.eval v) (len.eval v))
  have isZero:=zero_value (cap-len.eval v) (len.eval v) m
  have init:agree cap fresh_ (memory xs):=by
    intro i hi
    by_cases short:i<len.eval v
    · exact (map_outside _ _ _ _ _ m i (.inl short)).trans (input _ (short.trans_eq size))
    · have at_:i-len.eval v<cap-len.eval v:=by omega
      have bit: fresh_ (len.eval v+(i-len.eval v):ℕ)=(0:ℕ).testBit (i-len.eval v):=(low_at ..).mp isZero ⟨_,at_⟩
      rw [Nat.add_sub_of_le (by omega:len.eval v ≤ i),Nat.zero_testBit] at bit
      exact bit.trans (memory_blank _ _ (Or.inr (by omega))).symm
  have full:=same_rows (F.rows v) (NativeFamilyGuard.inside_ceiling F (len.plus out) v) fresh_ (memory xs) init
  simp only [run,Family.rows,rows_append,zero_template,Term.minus,Term.eval,Bin.eval]
  exact fun i h=>full i (by change i<cap;omega)

#print axioms fresh
end Paper7.PermissionExposedFreshRun
