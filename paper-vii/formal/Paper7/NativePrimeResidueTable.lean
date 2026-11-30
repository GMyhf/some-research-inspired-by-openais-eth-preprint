import Paper7.NativePrimeBinaryResidue

namespace Paper7.NativePrimeBinaryResidue
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  PermissionExposedPackingFormula NativeJetBinaryPower

def grid (b q n:Term d):Cuboid.Grid d:=⟨b,n.plus (.constant 1),.constant 1,q⟩
def top (b q n:Term d):Term d:=b.plus ((n.plus (.constant 1)).times q)
def formula (b q a:Term d):Formula (d+3):=
  expr b.up.up.up q.up.up.up a.up.up.up (Cuboid.tick d) (Cuboid.column d)
def family (b q a n:Term d):Family d:=(Cuboid.table (grid b q n) (formula b q a)).compile (top b q n)

theorem computed (b q a n:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (pos:0<q.eval v)
    (room:a.eval v+n.eval v≤b.eval v):
    let out:=rows 0 m ((family b q a n).rows v)
    (∀t≤n.eval v,∀x<q.eval v,out (site (b.eval v) (q.eval v) t x)=
      decide (x=value (q.eval v) (fun i=>m (a.eval v+i:ℕ)) t)) ∧ agree (b.eval v) out m:=by
  let B:=b.eval v;let Q:=q.eval v;let A:=a.eval v;let N:=n.eval v
  let ref_:=model m B Q A
  have initial:agree B m ref_:=Cuboid.view_before m B 1 Q _
  have cap:(grid b q n).base.eval v+(grid b q n).times.eval v*
      ((grid b q n).levels.eval v*(grid b q n).width.eval v)≤(top b q n).eval v:=by
    simp only [grid,top,Term.plus,Term.eval,Bin.eval,Term.times_value,Nat.one_mul];exact le_rfl
  have full:=Cuboid.memory (grid b q n) (formula b q a) v (top b q n) m ref_ cap initial (by
    intro t ht h hh x hx
    have hz:h=0:=by change h<1 at hh;omega
    subst h
    let w:=Cuboid.env v t 0 x
    have bv:b.up.up.up.eval w=B:=Cuboid.raised ..
    have qv:q.up.up.up.eval w=Q:=Cuboid.raised ..
    have av:a.up.up.up.eval w=A:=Cuboid.raised ..
    obtain ⟨tv,_,xv⟩:=Cuboid.selections v t 0 x
    have ok:=law b.up.up.up q.up.up.up a.up.up.up (Cuboid.tick d) (Cuboid.column d) w m
      (by rw [qv];exact pos) (by rw [av,tv,bv];change t<N+1 at ht;change A+N≤B at room;omega)
    rw [bv,qv,av,tv,xv] at ok
    have mv:ref_ (site B Q t x)=decide (x=value Q (fun i=>m (A+i:ℕ)) t):=
      Cuboid.view_cell m B 1 Q _ t 0 x (by decide) hx
    exact ⟨ok.1,(Bool.eq_iff_iff.mpr (ok.2.trans (by simp))).trans mv.symm⟩)
  refine ⟨?_,?_⟩
  · intro t ht x hx
    exact (full _ (Cuboid.inside B (N+1) 1 Q t 0 x (by omega) (by decide) hx)).trans
      (Cuboid.view_cell m B 1 Q _ t 0 x (by decide) hx)
  · intro i hi
    exact (full i (hi.trans_le (Nat.le_add_right ..))).trans (initial i hi).symm

end Paper7.NativePrimeBinaryResidue
#print axioms Paper7.NativePrimeBinaryResidue.computed
