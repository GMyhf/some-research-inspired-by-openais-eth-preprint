import Paper7.NativePrimeHornerField
import Paper7.NativePrimeResidueWord
import Paper7.NativeBinaryCopy

namespace Paper7.NativePrimeHorner
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  PermissionExposedPackingFormula

def scanBase (acc q:Term k):Term k:=acc.plus q
def residueAt (acc q n:Term k):Term k:=NativePrimeBinaryResidue.result (scanBase acc q) q n
def nextAt (acc q n:Term k):Term k:=(residueAt acc q n).plus q
def word (q gen acc coeff n:Term k):Family k:=
  .seq (NativePrimeBinaryResidue.family (scanBase acc q) q coeff n)
    (.seq (step q gen acc (residueAt acc q n) (nextAt acc q n))
      (copyTemplate q (nextAt acc q n) acc))

theorem word_computed (q gen acc coeff n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (g x c:ℕ)
    (pos:0<q.eval v) (gq:g<q.eval v) (xq:x<q.eval v) (small:c<2^(n.eval v))
    (gf:gen.eval v+q.eval v≤acc.eval v)
    (cf:coeff.eval v+n.eval v≤acc.eval v)
    (gb:∀j<q.eval v,m (gen.eval v+j:ℕ)=decide (j=g))
    (ab:∀j<q.eval v,m (acc.eval v+j:ℕ)=decide (j=x))
    (cb:view m (coeff.eval v) (n.eval v)=(BitStream.low (n.eval v) c []).reverse):
    let out:=rows 0 m ((word q gen acc coeff n).rows v)
    (∀j<q.eval v,out (acc.eval v+j:ℕ)=decide (j=(x*g+c)%q.eval v)) ∧
      ∀j:ℕ,j<acc.eval v→ out j=m j:=by
  let s:=rows 0 m ((NativePrimeBinaryResidue.family (scanBase acc q) q coeff n).rows v)
  let t:=rows 0 s ((step q gen acc (residueAt acc q n) (nextAt acc q n)).rows v)
  have sb:(scanBase acc q).eval v=acc.eval v+q.eval v:=rfl
  have rb:(residueAt acc q n).eval v=(scanBase acc q).eval v+n.eval v*q.eval v:=by
    simp only [residueAt,NativePrimeBinaryResidue.result,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have nb:(nextAt acc q n).eval v=(residueAt acc q n).eval v+q.eval v:=rfl
  have scan:=NativePrimeBinaryResidue.word (scanBase acc q) q coeff n v m c pos (by omega) small cb
  have go:∀j<q.eval v,s (gen.eval v+j:ℕ)=decide (j=g):=by
    intro j hj;exact (scan.2 _ (by omega)).trans (gb j hj)
  have ao:∀j<q.eval v,s (acc.eval v+j:ℕ)=decide (j=x):=by
    intro j hj;exact (scan.2 _ (by omega)).trans (ab j hj)
  have calc_:=computed q gen acc (residueAt acc q n) (nextAt acc q n) v s g x (c%q.eval v)
    pos gq xq (Nat.mod_lt _ pos) (by omega) (by omega) nb.symm.le go ao scan.1
  have eqmod:(x*g+c%q.eval v)%q.eval v=(x*g+c)%q.eval v:=by
    simp only [Nat.add_mod,Nat.mod_mod]
  have output:view t ((nextAt acc q n).eval v) (q.eval v)=
      List.ofFn (fun j:Fin (q.eval v)=>decide (j.val=(x*g+c)%q.eval v)):=by
    rw [view_ofFn]
    apply congrArg List.ofFn;funext j
    exact (calc_.1 j.val j.isLt).trans (by rw [eqmod])
  have cp:=copy_value (q.eval v) ((nextAt acc q n).eval v) (acc.eval v) t (Or.inr (by omega))
  dsimp only
  simp only [word,Family.rows,rows_append,copy_template]
  refine ⟨?_,?_⟩
  · intro j hj
    exact view_field _ _ _ _ (cp.trans output) ⟨j,hj⟩
  · intro j hj
    exact (copy_other _ _ _ j t (Or.inl hj)).trans ((calc_.2 j (by omega)).trans (scan.2 j (by omega)))

end Paper7.NativePrimeHorner
#print axioms Paper7.NativePrimeHorner.word_computed
