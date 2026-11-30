import Paper7.NativePrimeLogFormula

namespace Paper7.NativePrimePowerTable
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  PermissionExposedPackingFormula NativePrimeLogarithm

def logGrid (b q:Term d):Cuboid.Grid d:=⟨logBase b q,q,.constant 1,q.minus (.constant 1)⟩
def logTop (b q:Term d):Term d:=(logBase b q).plus (q.times (q.minus (.constant 1)))
def logFormula (b q:Term d):Formula (d+3):=
  logEntry b.up.up.up q.up.up.up (Cuboid.tick d) (Cuboid.column d)
def logs (b q:Term d):Family d:=(Cuboid.table (logGrid b q) (logFormula b q)).compile (logTop b q)

theorem logs_computed (b q:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (prime:(q.eval v).Prime) (table:Table (b.eval v) (q.eval v) m)
    (flags:∀g<q.eval v,m ((top b q).eval v+g:ℕ)=decide (g=generator (q.eval v))):
    let out:=rows 0 m ((logs b q).rows v)
    (∀a<q.eval v,∀e<q.eval v-1,out ((logBase b q).eval v+a*(q.eval v-1)+e:ℕ)=
      decide (0<a ∧ e=logarithm (q.eval v) (generator (q.eval v)) a)) ∧
      agree ((logBase b q).eval v) out m:=by
  let A:=b.eval v;let Q:=q.eval v;let B:=(logBase b q).eval v
  have floor_:(top b q).eval v≤B:=by change _≤(top b q).eval v+Q;omega
  have all_:=Cuboid.independent (logGrid b q) (logFormula b q) v (logTop b q) m
    (fun a _ e=>decide (0<a ∧ e=logarithm Q (generator Q) a))
    (by
      change B+Q*(1*(Q-1))≤B+(q.times (q.minus (.constant 1))).eval v
      rw [Nat.one_mul,Term.times_value];exact le_rfl) (by
      intro mem same a ha h hh e he
      have hz:h=0:=by change h<1 at hh;omega
      subst h
      let w:=Cuboid.env v a 0 e
      have bv:b.up.up.up.eval w=A:=Cuboid.raised ..
      have qv:q.up.up.up.eval w=Q:=Cuboid.raised ..
      obtain ⟨av,_,ev⟩:=Cuboid.selections v a 0 e
      have lb:(logBase b.up.up.up q.up.up.up).eval w=B:=by
        simp only [B,logBase,top,Term.plus,Term.eval,Bin.eval,Term.times_value,bv,qv]
        rfl
      have mt:Table A Q mem:=by
        intro t ht g hg x hx
        have lo:site A Q t g x<B:=
          (Cuboid.inside A Q Q Q t g x ht hg hx).trans_le (by
            simpa only [top,Term.plus,Term.eval,Bin.eval,Term.times_value] using floor_)
        exact (same _ lo).symm.trans (table t ht g hg x hx)
      have mf:∀g<Q,mem ((top b q).eval v+g:ℕ)=decide (g=generator Q):=by
        intro g hg
        have lo:(top b q).eval v+g<B:=by change _<(top b q).eval v+Q;omega
        exact (same _ lo).symm.trans (flags g hg)
      have flags_:∀g<q.up.up.up.eval w,
          mem ((top b.up.up.up q.up.up.up).eval w+g:ℕ)=decide (g=generator (q.up.up.up.eval w)):=by
        have tp:(top b.up.up.up q.up.up.up).eval w=(top b q).eval v:=by
          simp only [top,Term.plus,Term.eval,Bin.eval,Term.times_value,bv,qv];rfl
        rw [tp,qv];exact mf
      have law_:=log_law b.up.up.up q.up.up.up (Cuboid.tick d) (Cuboid.column d) w mem
        (Cuboid.index B 1 (Q-1) a 0 e)
        (by rwa [qv]) (by rw [av,qv];exact ha) (by rw [ev,qv];exact he)
        (by rw [lb];unfold Cuboid.index;omega) (by rw [bv,qv];exact mt) flags_
      rw [av,ev,qv] at law_
      exact ⟨law_.1,Bool.eq_iff_iff.mpr (law_.2.trans (by simp))⟩)
  refine ⟨?_,all_.2⟩
  intro a ha e he
  have value_:=all_.1 a ha 0 (by change 0<1;decide) e he
  simpa only [logGrid,Term.minus,Term.eval,Bin.eval,Cuboid.index,Nat.one_mul,Nat.zero_mul,Nat.add_zero] using value_

def program (b q:Term d):Family d:=.seq (family b q) (.seq (flags b q) (logs b q))

theorem complete (b q:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (prime:(q.eval v).Prime):
    let out:=rows 0 m ((program b q).rows v)
    (∀g<q.eval v,out ((top b q).eval v+g:ℕ)=decide (g=generator (q.eval v))) ∧
    (∀a<q.eval v,∀e<q.eval v-1,out ((logBase b q).eval v+a*(q.eval v-1)+e:ℕ)=
      decide (0<a ∧ e=logarithm (q.eval v) (generator (q.eval v)) a)) ∧ agree (b.eval v) out m:=by
  let p:=rows 0 m ((family b q).rows v)
  let g:=rows 0 p ((flags b q).rows v)
  obtain ⟨pt,po⟩:=computed b q v m (by have:=prime.two_le;omega)
  obtain ⟨gf,go⟩:=flags_computed b q v p prime pt
  have gt:Table (b.eval v) (q.eval v) g:=by
    intro t ht z hz x hx
    have bound:=Cuboid.inside (b.eval v) (q.eval v) (q.eval v) (q.eval v) t z x ht hz hx
    have lo:site (b.eval v) (q.eval v) t z x<(top b q).eval v:=by
      simpa only [top,Term.plus,Term.eval,Bin.eval,Term.times_value] using bound
    exact (go _ lo).trans (pt t ht z hz x hx)
  obtain ⟨lt,lo⟩:=logs_computed b q v g prime gt gf
  have base_le:b.eval v≤(top b q).eval v:=by
    simp only [top,Term.plus,Term.eval,Bin.eval,Term.times_value];omega
  have top_le:(top b q).eval v≤(logBase b q).eval v:=by
    change (top b q).eval v≤(top b q).eval v+q.eval v;omega
  simp only [program,Family.rows,rows_append]
  refine ⟨?_,lt,?_⟩
  · intro z hz
    exact (lo _ (by change _<(top b q).eval v+q.eval v;omega)).trans (gf z hz)
  · intro i hi
    exact (lo i (hi.trans_le (base_le.trans top_le))).trans ((go i (hi.trans_le base_le)).trans (po i hi))

end Paper7.NativePrimePowerTable
#print axioms Paper7.NativePrimePowerTable.complete
