import Paper7.NativePrimeLogarithm
import Paper7.AlgebraPermissionExposedPublicPowers
import Paper7.PermissionBarePhysicalArithmetic

/-! One fixed physical row source computes all small-prime power tables.
Each transition reads the preceding exponent row and performs a bounded
ordinary multiplication/remainder test; no power or log table is advice. -/
namespace Paper7.NativePrimePowerTable
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  PermissionExposedPackingFormula NativePrimeLogarithm

def addr (b q t g x:Term d):Term d:=Cuboid.operand b q q t g x
def site (a q t g x:ℕ):ℕ:=Cuboid.index a q q t g x
def model (old:ℤ→Bool) (a q:ℕ):ℤ→Bool:=
  Cuboid.view old a q q (fun t g x=>decide (x=power q g t))
def modF (x q y:Term d):Formula d:=
  PermissionBarePublicFormula.formula (PermissionBarePhysicalField.divMod true x q y)

theorem mod_law (x q y:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ) (pos:0<q.eval v):
    Means (modF x q y) v m dst (y.eval v=x.eval v%q.eval v):=by
  exact equal (PermissionBarePublicFormula.meaning _ v m dst)
    (PermissionBarePhysicalField.divMod_ok true x q y v pos)

def previous (b q t g x:Term d):Formula (d+1):=
  let j:Term (d+1):=.var (Fin.last d)
  .binary (· && ·) (modF (j.times g.up) q.up x.up)
    (.bit (addr b.up q.up (t.up.minus (.constant 1)) g.up j))
def expr (b q t g x:Term d):Formula d:=
  .branch t (.constant 0) (eqF x (.constant 1)) (.any q (previous b q t g x))

theorem loc (b q t g x:Term d) (v:Fin d→ℕ):
    (addr b q t g x).eval v=site (b.eval v) (q.eval v) (t.eval v) (g.eval v) (x.eval v):=
  Cuboid.operand_value ..

theorem law (b q t g x:Term d) (v:Fin d→ℕ) (old:ℤ→Bool)
    (pos:1<q.eval v) (gb:g.eval v<q.eval v):
    Means (expr b q t g x) v (model old (b.eval v) (q.eval v))
      (site (b.eval v) (q.eval v) (t.eval v) (g.eval v) (x.eval v))
      (x.eval v=power (q.eval v) (g.eval v) (t.eval v)):=by
  let a:=b.eval v;let Q:=q.eval v;let G:=g.eval v;let z:=x.eval v
  let m:=model old a Q;let dst:=site a Q (t.eval v) G z
  by_cases zero:t.eval v=0
  · apply PermissionExposedPackingFormula.if_true _ _ _ _ zero
    apply equal (eq_checked ..)
    rw [zero,power,Nat.mod_eq_of_lt pos];rfl
  · apply PermissionExposedPackingFormula.if_false _ _ _ _ zero
    let T:=t.eval v-1
    have later:t.eval v=T+1:=by dsimp [T];omega
    have each_ (j:ℕ) (hj:j<q.eval v):
        Means (previous b q t g x) (extend v j) m dst (z=(j*G)%Q ∧ j=power Q G T):=by
      let w:=extend v j;let J:Term (d+1):=.var (Fin.last d)
      have jv:J.eval w=j:=by simp only [J,w,Term.eval,extend,Fin.lastCases_last]
      have av:(addr b.up q.up (t.up.minus (.constant 1)) g.up J).eval w=site a Q T G j:=by
        rw [loc,Term.lifted,Term.lifted,Term.lifted,jv]
        change site a Q (t.up.eval w-1) G j=_;rw [Term.lifted]
      have past:Means (.bit (addr b.up q.up (t.up.minus (.constant 1)) g.up J)) w m dst
          (j=power Q G T):=by
        apply read_
        · rw [av];change site a Q T G j<site a Q (t.eval v) G z
          rw [later];exact Cuboid.before_next _ _ _ _ _ _ _ _ gb hj
        · rw [av,show m (site a Q T G j)=decide (j=power Q G T) from
            Cuboid.view_cell old _ _ _ _ _ _ _ gb hj,decide_eq_true_eq]
      have calc_:Means (modF (J.times g.up) q.up x.up) w m dst (z=(j*G)%Q):=by
        apply equal (mod_law _ _ _ w m dst (by rw [Term.lifted];omega))
        rw [Term.times_value,jv,Term.lifted,Term.lifted,Term.lifted]
      exact both _ _ calc_ past
    apply equal (any_ _ _ _ _ _ _ each_)
    change (∃j<Q,z=(j*G)%Q ∧ j=power Q G T) ↔ z=power Q G (t.eval v)
    rw [later,power]
    constructor
    · rintro ⟨j,_,eq,rfl⟩;exact eq
    · intro eq;exact ⟨power Q G T,power_small Q G T (by omega),eq,rfl⟩

def grid (b q:Term d):Cuboid.Grid d:=⟨b,q,q,q⟩
def top (b q:Term d):Term d:=b.plus (q.times (q.times q))
def formula (b q:Term d):Formula (d+3):=
  expr b.up.up.up q.up.up.up (Cuboid.tick d) (Cuboid.level d) (Cuboid.column d)
def family (b q:Term d):Family d:=(Cuboid.table (grid b q) (formula b q)).compile (top b q)

theorem computed (b q:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (pos:1<q.eval v):
    let a:=b.eval v;let Q:=q.eval v;let out:=rows 0 m ((family b q).rows v)
    (∀t<Q,∀g<Q,∀j<Q,out (site a Q t g j)=decide (j=power Q g t)) ∧ agree a out m:=by
  let g:=grid b q;let a:=b.eval v;let Q:=q.eval v;let ref_:=model m a Q
  have initial:agree a m ref_:=Cuboid.view_before m a Q Q _
  have cap:g.base.eval v+g.times.eval v*(g.levels.eval v*g.width.eval v)≤(top b q).eval v:=by
    simp only [top,Term.plus,Term.eval,Bin.eval,Term.times_value];exact le_rfl
  have checks:=Cuboid.memory g (formula b q) v (top b q) m ref_ cap initial (by
    intro i hi h hh j hj
    let w:=Cuboid.env v i h j
    have bv:b.up.up.up.eval w=a:=Cuboid.raised ..
    have qv:q.up.up.up.eval w=Q:=Cuboid.raised ..
    obtain ⟨iv,hv,jv⟩:=Cuboid.selections v i h j
    have ok:=law b.up.up.up q.up.up.up (Cuboid.tick d) (Cuboid.level d) (Cuboid.column d) w m
      (by rw [qv];exact pos) (by rw [qv,hv];exact hh)
    rw [bv,qv,iv,hv,jv] at ok
    have value_:(formula b q).value w ref_=ref_ (site a Q i h j):=by
      apply Bool.eq_iff_iff.mpr;apply ok.2.trans
      rw [show ref_ (site a Q i h j)=decide (j=power Q h i) from
        Cuboid.view_cell m _ _ _ _ _ _ _ hh hj,decide_eq_true_eq]
    exact ⟨ok.1,value_⟩)
  constructor
  · intro i hi h hh j hj
    exact (checks _ (Cuboid.inside a Q Q Q i h j hi hh hj)).trans
      (Cuboid.view_cell m _ _ _ _ _ _ _ hh hj)
  · intro i hi
    exact (checks _ (hi.trans_le (Nat.le_add_right ..))).trans (initial i hi).symm

end Paper7.NativePrimePowerTable
#print axioms Paper7.NativePrimePowerTable.computed
