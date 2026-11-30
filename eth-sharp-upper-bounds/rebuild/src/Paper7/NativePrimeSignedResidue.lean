import Paper7.NativePrimeResidueTable
import Paper7.CircuitLanguageResidueSlices

namespace Paper7.NativePrimeBinaryResidue
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  PermissionExposedPackingFormula NativeJetBinaryPower
open CircuitLanguages.Preparation.ResidueSlices

def signed (q:ℕ) (negative:Bool) (u:ℕ):ℕ:=if negative then (q-u)%q else u
def selected (b q n sign x:Term d):Formula (d+1):=
  .binary (· && ·) (.bit (addr b.up q.up n.up (index d)))
    (.choose (.bit sign.up)
      (NativePrimePowerTable.modF (q.up.minus (index d)) q.up x.up)
      (eqF x.up (index d)))
def signedEntry (b q n sign x:Term d):Formula d:=.any q (selected b q n sign x)

theorem signed_law (b q n sign x:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst u:ℕ)
    (pos:0<q.eval v) (small:u<q.eval v) (signlo:sign.eval v<b.eval v)
    (cap:(top b q n).eval v≤dst)
    (last_:∀j<q.eval v,m (site (b.eval v) (q.eval v) (n.eval v) j)=decide (j=u)):
    Means (signedEntry b q n sign x) v m dst (x.eval v=signed (q.eval v) (m (sign.eval v)) u):=by
  have bound:b.eval v≤(top b q n).eval v:=by
    simp only [top,Term.plus,Term.eval,Bin.eval,Term.times_value];omega
  have each_ (j:ℕ) (hj:j<q.eval v):Means (selected b q n sign x) (extend v j) m dst
      (j=u ∧ x.eval v=signed (q.eval v) (m (sign.eval v)) j):=by
    let w:=extend v j;let J:=index d
    have jv:J.eval w=j:=by simp only [J,w,index,Term.eval,extend,Fin.lastCases_last]
    have av:(addr b.up q.up n.up J).eval w=site (b.eval v) (q.eval v) (n.eval v) j:=by
      rw [loc,Term.lifted,Term.lifted,Term.lifted,jv]
    have prior:Means (.bit (addr b.up q.up n.up J)) w m dst (j=u):=by
      apply read_
      · rw [av]
        apply (Cuboid.inside (b.eval v) (n.eval v+1) 1 (q.eval v) (n.eval v) 0 j (by omega) (by decide) hj).trans_le
        simpa only [top,Term.plus,Term.eval,Bin.eval,Term.times_value,Nat.one_mul] using cap
      · rw [av,last_ j hj,decide_eq_true_eq]
    have key:(Formula.bit sign.up).Yields w m dst (m (sign.eval v)):=
      Formula.bit_yields sign.up w m (by rw [Term.lifted];exact signlo.trans_le (bound.trans cap))
        (by rw [Term.lifted])
    have yes:=NativePrimePowerTable.mod_law (q.up.minus J) q.up x.up w m dst (by rwa [Term.lifted])
    have no:=eq_checked x.up J w m dst
    have choice:=choose_law _ _ _ w m dst (m (sign.eval v)) key yes no
    have adapted:Means (.choose (.bit sign.up) (NativePrimePowerTable.modF (q.up.minus J) q.up x.up)
        (eqF x.up J)) w m dst (x.eval v=signed (q.eval v) (m (sign.eval v)) j):=by
      apply equal choice
      simp only [Term.minus,Term.eval,Bin.eval,jv,w,Term.lifted,signed]
      cases m (sign.eval v) <;>rfl
    exact both _ _ prior adapted
  apply equal (any_ _ _ _ _ _ _ each_)
  constructor
  · rintro ⟨j,_,rfl,h⟩;exact h
  · intro h;exact ⟨u,small,rfl,h⟩

def output (b q n sign:Term d):Family d:=paint q (top b q n)
  (signedEntry b.up q.up n.up sign.up (index d))
def program (b q a n sign:Term d):Family d:=.seq (family b q a n) (output b q n sign)

theorem signed_computed (b q a n sign:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (pos:0<q.eval v) (room:a.eval v+n.eval v≤b.eval v) (signlo:sign.eval v<b.eval v):
    let out:=rows 0 m ((program b q a n sign).rows v)
    (∀j<q.eval v,out ((top b q n).eval v+j:ℕ)=decide
      (j=signed (q.eval v) (m (sign.eval v)) (value (q.eval v) (fun i=>m (a.eval v+i:ℕ)) (n.eval v)))) ∧
      agree (b.eval v) out m:=by
  let before:=rows 0 m ((family b q a n).rows v)
  let u:=value (q.eval v) (fun i=>m (a.eval v+i:ℕ)) (n.eval v)
  obtain ⟨tab,old⟩:=computed b q a n v m pos room
  have sign_:before (sign.eval v)=m (sign.eval v):=old _ signlo
  have cap_:b.eval v≤(top b q n).eval v:=by
    simp only [top,Term.plus,Term.eval,Bin.eval,Term.times_value];omega
  have cell (j:ℕ) (_hj:j<q.eval v):
      Means (signedEntry b.up q.up n.up sign.up (index d)) (extend v j) before ((top b q n).eval v)
        (j=signed (q.eval v) (m (sign.eval v)) u):=by
    have top_:(top b.up q.up n.up).eval (extend v j)=(top b q n).eval v:=by
      simp only [top,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted]
    have law_:=signed_law b.up q.up n.up sign.up (index d) (extend v j) before ((top b q n).eval v) u
      (by rwa [Term.lifted]) (by rw [Term.lifted];exact Nat.mod_lt _ pos)
      (by rwa [Term.lifted,Term.lifted]) (by rw [top_])
      (by simpa only [Term.lifted] using tab (n.eval v) le_rfl)
    simpa only [Term.lifted,index,Term.eval,extend,Fin.lastCases_last,sign_] using law_
  obtain ⟨bits,kept⟩:=painted q (top b q n) (signedEntry b.up q.up n.up sign.up (index d)) v before
    (fun j hj=>(cell j hj).1)
  simp only [program,Family.rows,rows_append]
  refine ⟨?_,?_⟩
  · intro j hj;exact (bits ⟨j,hj⟩).trans (Bool.eq_iff_iff.mpr ((cell j hj).2.trans (by simp [u])))
  · intro i hi;exact (kept i (hi.trans_le cap_)).trans (old i hi)

end Paper7.NativePrimeBinaryResidue
#print axioms Paper7.NativePrimeBinaryResidue.signed_computed
