import Paper7.NativeOrderTest
import Paper7.NativeBitPredicateFold
import Paper7.NativeAKSParameters

namespace Paper7.NativeOrderMachine
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def work (dst:Term h):Term h:=dst.plus (.constant 1)
def body (w r n dst:Term h):Family (h+1):=
  NativeOrderTest.program w.up ((Term.var (Fin.last h)).plus (.constant 1)) r.up n.up (work dst.up)
def answer (w dst:Term h):Term (h+1):=NativeOrderTest.resultAt w.up (work dst.up)
def program (w K r n dst:Term h):Family h:=
  NativeBitPredicateFold.program (body w r n dst) (answer w dst) dst K (fun a b=>a && !b) true

theorem computed (w K r n dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (positive:0<w.eval v) (rp:0<r.eval v) (rf:r.eval v<2^w.eval v)
    (powers:∀i,0 < i→i≤K.eval v→N^i<2^w.eval v)
    (nf:n.eval v+w.eval v≤dst.eval v)
    (raw:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((program w K r n dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      out (dst.eval v)=decide (∀i<K.eval v,N^(i+1)%r.eval v≠1):=by
  have each (i:ℕ) (hi:i<K.eval v) (t:ℤ→Bool) (old:∀j:ℕ,j<dst.eval v → t j=m j):
      let out:=rows 0 t ((body w r n dst).rows (extend v i))
      (∀j:ℕ,j<dst.eval v+1 → out j=t j) ∧
        out ((answer w dst).eval (extend v i))=decide (N^(i+1)%r.eval v=1):=by
    have nnow:view t (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
      (below_view m t (dst.eval v) _ _ old nf).trans raw
    have run_:=NativeOrderTest.tested w.up ((Term.var (Fin.last h)).plus (.constant 1)) r.up n.up
      (work dst.up) (extend v i) t
    repeat rw [Term.lifted] at run_
    simp only [work,Term.plus,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last] at run_
    exact run_ N positive rp rf (powers (i+1) (by omega) (by omega)) (by omega) nnow
  have all_:=NativeBitPredicateFold.computed (body w r n dst) (answer w dst) dst K (fun a b=>a && !b) true v m
    (fun i=>decide (N^(i+1)%r.eval v=1)) each
  rw [NativeBitPredicateFold.none_value] at all_
  exact all_

theorem avoids_iff (N K r:ℕ) (np:0<N) (rp:1<r):
    (∀i<K,N^(i+1)%r≠1) ↔ ∀i,0 < i→i≤K→¬r∣N^i-1:=by
  have residue (i:ℕ):r∣N^i-1 ↔ N^i%r=1:=by
    rw [←Nat.modEq_iff_dvd' (Nat.one_le_pow i N np)]
    change 1%r=N^i%r ↔ N^i%r=1
    rw [Nat.mod_eq_of_lt rp]
    exact eq_comm
  constructor
  · intro tests i lo hi
    rw [residue]
    have h:=tests (i-1) (by omega)
    simpa only [Nat.sub_add_cancel lo] using h
  · intro tests i hi eq_
    exact tests (i+1) (by omega) (by omega) ((residue (i+1)).mpr eq_)

end Paper7.NativeOrderMachine
#print axioms Paper7.NativeOrderMachine.computed
#print axioms Paper7.NativeOrderMachine.avoids_iff
