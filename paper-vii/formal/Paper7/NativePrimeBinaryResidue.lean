import Paper7.NativePrimePowerTable
import Paper7.NativeBinaryIntegerCodec

/-! Reduce a genuinely arbitrary-length binary magnitude modulo a small
prime by scanning its original bits. Intermediate arithmetic is bounded
by the prime, independently of the magnitude represented by the file. -/
namespace Paper7.NativePrimeBinaryResidue
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter BooleanTree
  PermissionExposedPackingFormula NativeJetBinaryPower

def value (q:ℕ) (bits:ℕ→Bool) (n:ℕ):ℕ:=number bits n%q
theorem next (q:ℕ) (bits:ℕ→Bool) (n:ℕ):
    value q bits (n+1)=(2*value q bits n+if bits n then 1 else 0)%q:=by
  simp only [value,number,Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

def addr (b q t x:Term d):Term d:=Cuboid.operand b (.constant 1) q t (.constant 0) x
def site (b q t x:ℕ):ℕ:=Cuboid.index b 1 q t 0 x
def model (old:ℤ→Bool) (b q a:ℕ):ℤ→Bool:=Cuboid.view old b 1 q
  (fun t _ x=>decide (x=value q (fun i=>old (a+i:ℕ)) t))
def incoming (a t:Term d):Term d:=a.plus (t.minus (.constant 1))
def stepF (b q a t x:Term d):Formula (d+1):=
  let j:Term (d+1):=.var (Fin.last d)
  .binary (· && ·) (.bit (addr b.up q.up (t.up.minus (.constant 1)) j))
    (.choose (.bit (incoming a.up t.up))
      (NativePrimePowerTable.modF (((Term.constant 2).times j).plus (.constant 1)) q.up x.up)
      (NativePrimePowerTable.modF ((Term.constant 2).times j) q.up x.up))
def expr (b q a t x:Term d):Formula d:=
  .branch t (.constant 0) (eqF x (.constant 0)) (.any q (stepF b q a t x))

theorem loc (b q t x:Term d) (v:Fin d→ℕ):
    (addr b q t x).eval v=site (b.eval v) (q.eval v) (t.eval v) (x.eval v):=Cuboid.operand_value ..

theorem choose_law (key yes no:Formula d) (v:Fin d→ℕ) (m:ℤ→Bool) (dst:ℕ) (bit:Bool)
    {p r:Prop} (hk:key.Yields v m dst bit) (hy:Means yes v m dst p) (hn:Means no v m dst r):
    Means (.choose key yes no) v m dst (if bit then p else r):=by
  refine ⟨⟨⟨hk.1,hy.1⟩,hk.1,hn.1⟩,?_⟩
  rw [Formula.choose_value,hk.2]
  cases bit with
  | false=>simpa only [Bool.false_eq_true,_root_.if_false] using hn.2
  | true=>simpa only [_root_.if_true] using hy.2

theorem law (b q a t x:Term d) (v:Fin d→ℕ) (old:ℤ→Bool) (pos:0<q.eval v)
    (room:a.eval v+t.eval v≤b.eval v):
    Means (expr b q a t x) v (model old (b.eval v) (q.eval v) (a.eval v))
      (site (b.eval v) (q.eval v) (t.eval v) (x.eval v))
      (x.eval v=value (q.eval v) (fun i=>old (a.eval v+i:ℕ)) (t.eval v)):=by
  let B:=b.eval v;let Q:=q.eval v;let A:=a.eval v;let X:=x.eval v
  let bits:=fun i:ℕ=>old (A+i:ℕ)
  let m:=model old B Q A;let dst:=site B Q (t.eval v) X
  by_cases zero:t.eval v=0
  · apply PermissionExposedPackingFormula.if_true _ _ _ _ zero
    apply equal (eq_checked ..)
    rw [zero,value,number,Nat.zero_mod];rfl
  · apply PermissionExposedPackingFormula.if_false _ _ _ _ zero
    let T:=t.eval v-1
    have later:t.eval v=T+1:=by dsimp [T];omega
    have each_ (j:ℕ) (hj:j<Q):Means (stepF b q a t x) (extend v j) m dst
        (j=value Q bits T ∧ X=(2*j+if bits T then 1 else 0)%Q):=by
      let w:=extend v j;let J:Term (d+1):=.var (Fin.last d)
      have jv:J.eval w=j:=by simp only [w,J,Term.eval,extend,Fin.lastCases_last]
      have av:(addr b.up q.up (t.up.minus (.constant 1)) J).eval w=site B Q T j:=by
        rw [loc,Term.lifted,Term.lifted,jv]
        change site B Q (t.up.eval w-1) j=_;rw [Term.lifted]
      have past:Means (.bit (addr b.up q.up (t.up.minus (.constant 1)) J)) w m dst (j=value Q bits T):=by
        apply read_
        · rw [av];change site B Q T j<site B Q (t.eval v) X
          rw [later];exact Cuboid.before_next _ _ _ _ _ _ _ _ (by decide) hj
        · rw [av,show m (site B Q T j)=decide (j=value Q bits T) from
            Cuboid.view_cell old _ _ _ _ _ _ _ (by decide) hj,decide_eq_true_eq]
      have iv:(incoming a.up t.up).eval w=A+T:=by
        simp only [incoming,Term.plus,Term.minus,Term.eval,Bin.eval,w,Term.lifted];rfl
      have low:A+T<B:=by change A+t.eval v≤B at room;omega
      have key:(Formula.bit (incoming a.up t.up)).Yields w m dst (bits T):=by
        apply Formula.bit_yields
        · rw [iv];unfold dst site Cuboid.index;omega
        · rw [iv]
          exact (Cuboid.view_before old B 1 Q _ _ low).symm
      have yes:=NativePrimePowerTable.mod_law (((Term.constant 2).times J).plus (.constant 1)) q.up x.up w m dst
        (by rw [Term.lifted];exact pos)
      have no:=NativePrimePowerTable.mod_law ((Term.constant 2).times J) q.up x.up w m dst
        (by rw [Term.lifted];exact pos)
      have picked:=choose_law _ _ _ w m dst (bits T) key yes no
      have calc_:Means (.choose (.bit (incoming a.up t.up))
          (NativePrimePowerTable.modF (((Term.constant 2).times J).plus (.constant 1)) q.up x.up)
          (NativePrimePowerTable.modF ((Term.constant 2).times J) q.up x.up)) w m dst
          (X=(2*j+if bits T then 1 else 0)%Q):=by
        apply equal picked
        simp only [Term.times_value,jv,Term.plus,Term.eval,Bin.eval,w,Term.lifted]
        cases bits T <;>simp [X,Q]
      exact both _ _ past calc_
    apply equal (any_ _ _ _ _ _ _ each_)
    rw [later,next]
    constructor
    · rintro ⟨j,_,rfl,h⟩;exact h
    · intro h;exact ⟨value Q bits T,Nat.mod_lt _ pos,rfl,h⟩

end Paper7.NativePrimeBinaryResidue
#print axioms Paper7.NativePrimeBinaryResidue.law
