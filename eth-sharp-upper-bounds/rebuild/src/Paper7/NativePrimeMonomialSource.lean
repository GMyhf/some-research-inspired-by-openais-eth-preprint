import Paper7.NativePrimeMonomialLookup

namespace Paper7.NativePrimeMonomial
open NativePrimeLogarithm WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  PermissionExposedPackingFormula NativeJetBinaryPower

def residueBase (b q:Term d):Term d:=NativePrimePowerTable.logTop b q
def residueAt (b q n:Term d):Term d:=NativePrimeBinaryResidue.top (residueBase b q) q n
def outputAt (b q n:Term d):Term d:=(residueAt b q n).plus q
def sourceProgram (b q a n sign:Term d):Family d:=.seq (NativePrimePowerTable.program b q)
  (.seq (NativePrimeBinaryResidue.program (residueBase b q) q a n sign)
    (program b q (residueAt b q n) (outputAt b q n)))

theorem base_le (b q:Term d) (v:Fin d→ℕ):b.eval v≤(residueBase b q).eval v:=by
  simp only [residueBase,NativePrimePowerTable.logTop,NativePrimePowerTable.logBase,NativePrimePowerTable.top,
    Term.plus,Term.minus,Term.eval,Bin.eval,Term.times_value];omega

theorem original (b q a n sign:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (prime:(q.eval v).Prime) (room:a.eval v+n.eval v≤b.eval v) (signlo:sign.eval v<b.eval v):
    let r:=NativePrimeBinaryResidue.signed (q.eval v) (m (sign.eval v))
      (NativePrimeBinaryResidue.value (q.eval v) (fun i=>m (a.eval v+i:ℕ)) (n.eval v))
    let out:=rows 0 m ((sourceProgram b q a n sign).rows v)
    ∀e<q.eval v-1,out ((outputAt b q n).eval v+e:ℕ)=
      decide (0<r ∧ e=logarithm (q.eval v) (generator (q.eval v)) r):=by
  let Q:=q.eval v
  let first_:=rows 0 m ((NativePrimePowerTable.program b q).rows v)
  let second_:=rows 0 first_ ((NativePrimeBinaryResidue.program (residueBase b q) q a n sign).rows v)
  let r:=NativePrimeBinaryResidue.signed Q (m (sign.eval v))
    (NativePrimeBinaryResidue.value Q (fun i=>m (a.eval v+i:ℕ)) (n.eval v))
  have positive:0<Q:=prime.pos
  obtain ⟨_,logs,kept⟩:=NativePrimePowerTable.complete b q v m prime
  have oldmag:NativePrimeBinaryResidue.value Q (fun i=>first_ (a.eval v+i:ℕ)) (n.eval v)=
      NativePrimeBinaryResidue.value Q (fun i=>m (a.eval v+i:ℕ)) (n.eval v):=by
    unfold NativePrimeBinaryResidue.value
    apply congrArg (·%Q);apply number_congr
    intro i hi;exact kept _ (by omega)
  have oldsign:first_ (sign.eval v)=m (sign.eval v):=kept _ signlo
  obtain ⟨res,saved⟩:=NativePrimeBinaryResidue.signed_computed (residueBase b q) q a n sign v first_ positive
    (room.trans (base_le b q v)) (signlo.trans_le (base_le b q v))
  have vals:∀z<Q,second_ ((residueAt b q n).eval v+z:ℕ)=decide (z=r):=by
    intro z hz
    have h:=res z hz
    change _=decide (z=NativePrimeBinaryResidue.signed Q (first_ (sign.eval v))
      (NativePrimeBinaryResidue.value Q (fun i=>first_ (a.eval v+i:ℕ)) (n.eval v))) at h
    rw [oldsign,oldmag] at h;exact h
  have tab:∀z<Q,∀e<Q-1,second_ ((NativePrimePowerTable.logBase b q).eval v+z*(Q-1)+e:ℕ)=
      decide (0<z ∧ e=logarithm Q (generator Q) z):=by
    intro z hz e he
    have lo:(NativePrimePowerTable.logBase b q).eval v+z*(Q-1)+e<(residueBase b q).eval v:=by
      have bound:=Nat.mul_le_mul_right (Q-1) hz
      rw [Nat.succ_mul] at bound
      simp only [residueBase,NativePrimePowerTable.logTop,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.minus]
      change (NativePrimePowerTable.logBase b q).eval v+z*(Q-1)+e<
        (NativePrimePowerTable.logBase b q).eval v+Q*(Q-1)
      omega
    exact (saved _ lo).trans (logs z hz e he)
  have rsmall:r<Q:=by
    unfold r NativePrimeBinaryResidue.signed
    split <;>exact Nat.mod_lt _ positive
  have after_:(residueBase b q).eval v≤(residueAt b q n).eval v:=by
    simp only [residueAt,NativePrimeBinaryResidue.top,Term.plus,Term.eval,Bin.eval,Term.times_value];omega
  have output_:(outputAt b q n).eval v=(residueAt b q n).eval v+Q:=rfl
  have completed:=computed b q (residueAt b q n) (outputAt b q n) v second_ r rsmall
    (after_.trans (by rw [output_];omega)) (by rw [output_]) vals tab
  simp only [sourceProgram,Family.rows,rows_append]
  exact completed.1

end Paper7.NativePrimeMonomial
#print axioms Paper7.NativePrimeMonomial.original
