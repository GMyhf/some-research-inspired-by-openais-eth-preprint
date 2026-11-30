import Paper7.NativeSourceTriple
import Paper7.NativeFamilySubcall

/-! A fixed physical input permutation keeps the public payload before
all private choices. It copies the three original blocks, clears the
complete callee window, and invokes the same finite-source program. -/
namespace Paper7.NativeSourceRotation
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def lengthT (w middle payload:Term d):Term d:=(w.plus middle).plus payload
def baseT (w middle payload:Term d):Term d:=(lengthT w middle payload).plus (lengthT w middle payload)
def flagT (w middle payload live:Term d):Term d:=(baseT w middle payload).plus live
def assemble (w middle payload:Term d):Family d:=NativeSourceTriple.codeT w middle payload
  (payload.plus middle) payload (.constant 0) (lengthT w middle payload)
@[irreducible] def program (F:Family k) (args:Fin k→Term d) (w middle payload live:Term d):Family d:=
  .seq (assemble w middle payload) (NativeFamilySubcall.code F args (lengthT w middle payload)
    (lengthT w middle payload) (baseT w middle payload) live)

theorem assembled (w middle payload:Term d) (v:Fin d→ℕ) (ys mid pay:List Bool)
    (ly:ys.length=w.eval v) (lm:mid.length=middle.eval v) (lp:pay.length=payload.eval v):
    view (rows 0 (NativeBinary.memory (pay++(mid++ys))) ((assemble w middle payload).rows v))
      ((lengthT w middle payload).eval v) ((lengthT w middle payload).eval v)=ys++mid++pay:=by
  let m:=NativeBinary.memory (pay++(mid++ys))
  let W:=w.eval v;let M:=middle.eval v;let P:=payload.eval v
  have data:=memory_view (pay++(mid++ys))
  obtain ⟨p0,p1⟩:=view_split m 0 pay (mid++ys) data
  obtain ⟨m0,y0⟩:=view_split m (0+pay.length) mid ys p1
  have p:view m 0 P=pay:=by simpa only [lp] using p0
  have b:view m P M=mid:=by simpa only [Nat.zero_add,lp,lm] using m0
  have y:view m (P+M) W=ys:=by simpa only [Nat.zero_add,lp,lm,ly] using y0
  have put:=NativeSourceTriple.value W M P (P+M) P 0 (W+M+P) m
    (by omega) (by omega) (by omega)
  rw [y,b,p] at put
  simpa only [assemble,NativeSourceTriple.printed,lengthT,Term.plus,Term.eval,Bin.eval] using put.2

theorem value (F:Family k) (args:Fin k→Term d) (w middle payload live:Term d) (v:Fin d→ℕ)
    (ys mid pay:List Bool) (ly:ys.length=w.eval v) (lm:mid.length=middle.eval v) (lp:pay.length=payload.eval v):
    rows 0 (NativeBinary.memory (pay++(mid++ys))) ((program F args w middle payload live).rows v)
      ((flagT w middle payload live).eval v)=
      rows 0 (NativeBinary.memory (ys++mid++pay)) (F.rows (Family.Window.args args v)) (live.eval v):=by
  let m:=rows 0 (NativeBinary.memory (pay++(mid++ys))) ((assemble w middle payload).rows v)
  have len:(lengthT w middle payload).eval v=(ys++mid++pay).length:=by
    simp only [lengthT,Term.plus,Term.eval,Bin.eval,List.length_append,ly,lm,lp]
  have fit:(lengthT w middle payload).eval v+(lengthT w middle payload).eval v≤(baseT w middle payload).eval v:=le_rfl
  have run_:=NativeFamilySubcall.value F args (lengthT w middle payload) (lengthT w middle payload)
    (baseT w middle payload) live v m (ys++mid++pay) len fit (assembled w middle payload v ys mid pay ly lm lp)
  have h:=run_.2 (live.eval v) (NativeFamilySubcall.live_bound F args (lengthT w middle payload) live v)
  rw [program]
  simp only [Family.rows,rows_append]
  exact h

#print axioms assembled
#print axioms value
end Paper7.NativeSourceRotation
