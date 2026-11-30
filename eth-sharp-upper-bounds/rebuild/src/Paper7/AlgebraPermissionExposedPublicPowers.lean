import Paper7.AlgebraPermissionExposedPackingFormula
import Paper7.WordMultiTapeCuboidReadOnly

/-! A bounded public table compares x with 2^j without expanding a
large exponent or assuming an exponentiation gate. Row j+1 scans the
earlier bounded values whose double is the current value. -/
namespace Paper7.PermissionExposedPublicPowers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  PermissionExposedPackingFormula
def inc (n:Term d):=n.plus (.constant 1)
def addr (b limit t x:Term d):=Cuboid.operand b (.constant 1) (inc limit) t (.constant 0) x
def site (a N t x:ℕ):=Cuboid.index a 1 (N+1) t 0 x
def model (old:ℤ→Bool) (a N:ℕ):=Cuboid.view old a 1 (N+1) (fun t _ x=>decide (x=2^t))
def previous (b lim t x:Term d):Formula (d+1):=
  let j:Term (d+1):=.var (Fin.last d)
  .binary (· && ·) (eqF (j.plus j) x.up) (.bit (addr b.up lim.up (t.up.minus (.constant 1)) j))
def expr (b lim t x:Term d):Formula d:=
  .branch t (.constant 0) (eqF x (.constant 1)) (.any (inc lim) (previous b lim t x))

theorem loc (b lim t x:Term d) (v:Fin d→ℕ):(addr b lim t x).eval v=site (b.eval v) (lim.eval v) (t.eval v) (x.eval v):=by
  rw [addr,Cuboid.operand_value];rfl
theorem law (b lim t x:Term d) (v:Fin d→ℕ) (old:ℤ→Bool) (small:x.eval v≤lim.eval v):
    Means (expr b lim t x) v (model old (b.eval v) (lim.eval v)) (site (b.eval v) (lim.eval v) (t.eval v) (x.eval v))
      (x.eval v=2^(t.eval v)):=by
  let a:=b.eval v;let N:=lim.eval v;let m:=model old a N
  let z:=x.eval v;let dst:=site a N (t.eval v) z
  by_cases zero:t.eval v=0
  · apply PermissionExposedPackingFormula.if_true _ _ _ _ zero
    apply equal (eq_checked _ _ _ _ _)
    rw [zero,pow_zero];rfl
  · apply PermissionExposedPackingFormula.if_false _ _ _ _ zero
    let T:=t.eval v-1
    have later:t.eval v=T+1:=by dsimp [T];omega
    have each_ (j:ℕ) (hj:j<(inc lim).eval v):
        Means (previous b lim t x) (extend v j) m dst (j+j=z ∧ j=2^T):=by
      let w:=extend v j;let J:Term (d+1):=.var (Fin.last d)
      have jv:J.eval w=j:=by simp only [J,w,Term.eval,extend,Fin.lastCases_last]
      have av:(addr b.up lim.up (t.up.minus (.constant 1)) J).eval w=site a N T j:=by
        rw [loc,Term.lifted,Term.lifted,jv]
        change site a N (t.up.eval w-1) j=_;rw [Term.lifted]
      have cap:j<N+1:=hj
      have read_:Means (.bit (addr b.up lim.up (t.up.minus (.constant 1)) J)) w m dst (j=2^T):=by
        apply read_
        · rw [av];change site a N T j<site a N (t.eval v) z;rw [later]
          exact Cuboid.before_next _ _ _ _ _ _ _ _ (by decide) cap
        · rw [av,show m (site a N T j)=decide (j=2^T) from Cuboid.view_cell old _ _ _ _ _ _ _ (by decide) cap,decide_eq_true_eq]
      have sum_:Means (eqF (J.plus J) x.up) w m dst (j+j=z):=by
        apply equal (eq_checked ..);change J.eval w+J.eval w=x.up.eval w ↔ _
        rw [jv,Term.lifted]
      exact both _ _ sum_ read_
    apply equal (any_ _ _ _ _ _ _ each_)
    change (∃j<N+1,j+j=z ∧ j=2^T) ↔ z=2^t.eval v
    rw [later,pow_succ]
    constructor
    · rintro ⟨j,_,eq,rfl⟩;omega
    · intro eq;refine ⟨2^T,?_,by omega,rfl⟩
      change z≤N at small;omega

def grid (b lim:Term d):Cuboid.Grid d:=⟨b,inc lim,.constant 1,inc lim⟩
def top (b lim:Term d):=b.plus ((inc lim).times (inc lim))
def formula (b lim:Term d):=expr b.up.up.up lim.up.up.up (Cuboid.tick d) (Cuboid.column d)
def family (b lim:Term d):Family d:=(Cuboid.table (grid b lim) (formula b lim)).compile (top b lim)

theorem computed (b lim:Term d) (v:Fin d→ℕ) (m:ℤ→Bool):
    let a:=b.eval v;let N:=lim.eval v;let out:=rows 0 m ((family b lim).rows v)
    (∀t≤N,∀j≤N,out (site a N t j)=decide (j=2^t)) ∧ agree a out m:=by
  let g:=grid b lim;let a:=b.eval v;let N:=lim.eval v;let ref_:=model m a N
  have initial:agree a m ref_:=Cuboid.view_before m a 1 (N+1) _
  have cap:g.base.eval v+g.times.eval v*(g.levels.eval v*g.width.eval v)≤(top b lim).eval v:=by
    change a+(N+1)*(1*(N+1))≤a+((inc lim).times (inc lim)).eval v
    rw [Nat.one_mul,Term.times_value];exact le_rfl
  have checks:=Cuboid.memory g (formula b lim) v (top b lim) m ref_ cap initial (by
    intro i hi h hh j hj
    have clean:h=0:=by change h<1 at hh;omega
    subst h
    let w:=Cuboid.env v i 0 j
    have bv:b.up.up.up.eval w=a:=Cuboid.raised ..
    have nv:lim.up.up.up.eval w=N:=Cuboid.raised ..
    obtain ⟨iv,_,jv⟩:=Cuboid.selections v i 0 j
    have jp:j<N+1:=hj
    have ok:=law b.up.up.up lim.up.up.up (Cuboid.tick d) (Cuboid.column d) w m (by rw [nv,jv];omega)
    rw [bv,nv,iv,jv] at ok
    have value_:(formula b lim).value w ref_=ref_ (site a N i j):=by
      apply Bool.eq_iff_iff.mpr;apply ok.2.trans
      rw [show ref_ (site a N i j)=decide (j=2^i) from Cuboid.view_cell m _ _ _ _ _ _ _ (by decide) jp,decide_eq_true_eq]
    exact ⟨ok.1,value_⟩)
  constructor
  · intro i hi j hj
    exact (checks _ (Cuboid.inside a (N+1) 1 (N+1) i 0 j (by omega) (by decide) (by omega))).trans
      (Cuboid.view_cell m _ _ _ _ _ _ _ (by decide) (by omega))
  · intro i hi
    exact (checks _ (hi.trans_le (Nat.le_add_right ..))).trans (initial i hi).symm

#print axioms law
#print axioms computed
end Paper7.PermissionExposedPublicPowers
