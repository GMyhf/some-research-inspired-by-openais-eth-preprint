import Paper7.QuadraticVerifierPhysicalArrays

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter

def marker (N S e i : Term k):Formula k:=.branch i (.constant 0) (status true N S e)
  (.branch i (.constant 1) (status false N S e) (isCurved N (rowAt N e (i.minus (.constant 2)))))
def tagBit (qs : List (Poly n)) (i : ℕ):Bool:=
  if i=0 then stateFlag true qs else if i=1 then stateFlag false qs else curved (entry qs (i-2))

theorem marker_value (N S e i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (dst : ℕ) (qs : List (Poly n))
    (dim:N.eval v=n) (size:S.eval v=qs.length) (bound:i.eval v<qs.length+2) (store:Bank m dst (e.eval v) qs):
    (marker N S e i).Yields v m dst (tagBit qs (i.eval v)):=by
  unfold marker;apply branch_yields
  · intro eq;change i.eval v=0 at eq
    rw [tagBit,if_pos eq];exact status_value true N S e v m dst qs store dim size
  · intro ne;change i.eval v≠0 at ne;apply branch_yields
    · intro eq;change i.eval v=1 at eq
      rw [tagBit,if_neg ne,if_pos eq];exact status_value false N S e v m dst qs store dim size
    · intro nope;change i.eval v≠1 at nope
      have h:i.eval v-2<qs.length:=by omega
      have good:=store ⟨i.eval v-2,h⟩
      rw [tagBit,if_neg ne,if_neg nope]
      apply curved_value (dim:=dim)
      simpa only [row_value,dim,Term.minus,Term.eval,Bin.eval,entry,List.getElem?_eq_getElem h,Option.getD_some] using good

def markPattern (N S e : Term k):Formula (k+3):=marker N.up.up.up S.up.up.up e.up.up.up (level k)
def markers (N S e dest : Term k):Family k:=writeRect (S.plus (.constant 2)) (.constant 1) dest (markPattern N S e)

theorem actual_markers (N S e dest : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (qs : List (Poly n))
    (dim:N.eval v=n) (size:S.eval v=qs.length) (store:Bank m (dest.eval v) (e.eval v) qs):
    let out:=rows 0 m ((markers N S e dest).rows v)
    (∀i<qs.length+2,out (dest.eval v+i:ℕ)=tagBit qs i) ∧ agree (dest.eval v) out m:=by
  have eq: (S.plus (.constant 2)).eval v=qs.length+2:=by change S.eval v+2=qs.length+2;rw [size]
  have total:=array (S.plus (.constant 2)) (.constant 1) dest (markPattern N S e) v m (fun i _=>tagBit qs i) (by
    intro mem prior i hi j hj
    have z:j=0:=by change j<1 at hj;omega
    subst j;let V:=env v 0 i 0
    let bound:=dest.eval v+i*(.constant 1 : Term k).eval v+0
    have info:=marker_value N.up.up.up S.up.up.up e.up.up.up (level k) V mem bound qs
      ((raised ..).trans dim) ((raised ..).trans size)
      (by rw [show (level k).eval V=i from (selections ..).2.1];exact hi.trans_eq eq)
      (by rw [show e.up.up.up.eval V=e.eval v from raised ..];exact lift_bank store prior (by dsimp [bound];omega))
    simpa only [markPattern,V,(selections v 0 i 0).2.1] using info)
  refine ⟨?_,total.2⟩;intro i hi
  simpa only [Term.eval,Nat.mul_one,Nat.add_zero] using total.1 i (hi.trans_eq eq.symm) 0 (by change 0<1;decide)

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.actual_markers

