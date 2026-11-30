import Paper7.AlgebraPermissionModulusSchedule
import Paper7.AlgebraPermissionModulusTest

/-! The ordinary machine locates the highest one of max(2,s)-1
in its own generated mask bank. It takes no externally computed
logarithm, degree, power of two, or candidate file. -/
namespace Paper7.PermissionModulusFlag
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter PermissionModulusPredicate
  PermissionModulusTest PermissionModulusSchedule
def edgesT (s:Term h):Term h:=s.plus ((Term.constant 2).minus s)
def widthT (s:Term h):Term h:=(Term.constant 4).times (s.plus (.constant 2))
def countT (s:Term h):Term h:=
  let m:=(Term.constant 2).times (s.plus (.constant 2));(m.times m).times (m.times m)
theorem edges_value (s:Term h) (v:Fin h→ℕ):(edgesT s).eval v=edges (s.eval v):=by
  change s.eval v+(2-s.eval v)=max 2 (s.eval v);omega
theorem width_value (s:Term h) (v:Fin h→ℕ):(widthT s).eval v=width (s.eval v):=by simp only [widthT,width,Term.times_value,Term.plus,Term.eval,Bin.eval]
theorem count_value (s:Term h) (v:Fin h→ℕ):(countT s).eval v=count (s.eval v):=by
  simp only [countT,count,Term.times_value,Term.plus,Term.eval,Bin.eval];ring

def flagT (s L:Term h):Test h:=
  let D:=widthT s;let a:=(edgesT s).minus (.constant 1)
  let top:=Test.branch L (.constant 0) (.fixed false) (digitT D a (L.minus (.constant 1)))
  let hi:=Test.sweep D (· && ·) true (.branch (L.up.minus index) (.constant 0)
    (.binary (fun x _=>!x) (digitT D.up a.up index) (.fixed false)) (.fixed true))
  .binary (· && ·) top hi
theorem flag_code (s L:Term h) (v:Fin h→ℕ) (raw:ℤ→Bool) (data:Data (width (s.eval v)) (count (s.eval v)) raw)
    (limit:L.eval v≤s.eval v+2):Correct (flagT s L) v (PermissionModulusDigits.dest (width (s.eval v)) (count (s.eval v)))
    raw (PermissionModulusSchedule.flag (s.eval v) (L.eval v)):=by
  let S:=s.eval v;let D:=widthT s;let a:=(edgesT s).minus (.constant 1)
  have dv:D.eval v=width S:=width_value ..;have av:a.eval v=edges S-1:=by change (edgesT s).eval v-1=_;rw [edges_value]
  have src:a.eval v<count S:=av ▸ (capacity S).2.2.2
  have input:Data (D.eval v) (count S) raw:=dv ▸ data
  have room:L.eval v-1<D.eval v:=by rw [dv];dsimp only [width,S];omega
  unfold flagT PermissionModulusSchedule.flag
  apply PermissionModulusTest.pair
  · apply branch
    · intro zero;change L.eval v=0 at zero
      simpa only [zero,lt_self_iff_false,decide_false,Bool.false_and] using yes false v (PermissionModulusDigits.dest (width S) (count S)) raw
    · intro pos;change L.eval v≠0 at pos;have up:0<L.eval v:=by omega
      have top:=PermissionModulusTest.digit D a (L.minus (.constant 1)) v (count S) raw input src
      simpa only [show (L.minus (.constant 1)).eval v=L.eval v-1 from rfl,av,dv,if_pos (dv ▸ room),up,decide_true,Bool.true_and] using top
  · rw [←dv]
    apply sweep;intro j hj
    apply branch
    · intro low
      have le:L.eval v≤j:=by
        change L.up.eval (extend v j)-index.eval (extend v j)=0 at low
        rw [Term.lifted,idx] at low;omega
      rw [if_pos le]
      have got:=PermissionModulusTest.digit D.up a.up index (extend v j) (count S) raw
        (by simpa only [Term.lifted] using input) (by simpa only [Term.lifted] using src)
      have neg:=PermissionModulusTest.pair (fun x _=>!x) got (yes false (extend v j) _ raw)
      have jD : j<D.eval v := hj
      simpa only [Term.lifted,idx,if_pos jD,av] using neg
    · intro high
      have lo:¬L.eval v≤j:=by
        change L.up.eval (extend v j)-index.eval (extend v j)≠0 at high
        rw [Term.lifted,idx] at high;omega
      rw [if_neg lo];exact yes true _ _ _
#print axioms flag_code
end Paper7.PermissionModulusFlag
