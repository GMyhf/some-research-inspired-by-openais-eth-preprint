import Paper7.BackdoorPhysicalCandidate

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
open Logic CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def face (k:ℕ):Coords (k+3):=⟨(last k).up.up,(last (k+1)).up,last (k+2)⟩
def site (v:Fin k→ℕ) (t:Triple n):Fin (k+3)→ℕ:=extend (extend (extend v t.first_.val) t.second.val) t.third.val
theorem face_names (v:Fin k→ℕ) (t:Triple n):Names (face k) (site v t) t:=by simp only [Names,face,site,Term.lifted,last_value,and_self]
def cube (N:Term k) (body:Formula (k+3)):Formula k:=.any N (.any N.up (.any N.up.up body))
theorem cube_test (N:Term k) (body:Formula (k+3)) (v:Fin k→ℕ) (m:ℤ→Bool) (D:ℕ) {P:Triple n→Prop}
    (sz:N.eval v=n) (each:∀t,Test body (site v t) m D (P t)):Test (cube N body) v m D (∃t,P t):=by
  have inner (i j:Fin n):Test (.any N.up.up body) (extend (extend v i.val) j.val) m D (∃h:Fin n,P ⟨i,j,h⟩):=by
    apply Test.anyFin _ _ _ _ _ (by simpa only [Term.lifted] using sz)
    exact fun h=>each ⟨i,j,h⟩
  have middle (i:Fin n):Test (.any N.up (.any N.up.up body)) (extend v i.val) m D (∃j h:Fin n,P ⟨i,j,h⟩):=by
    apply Test.anyFin _ _ _ _ _ (by simpa only [Term.lifted] using sz);exact inner i
  exact (Test.anyFin _ _ _ _ _ sz middle).congr ⟨fun ⟨i,j,h,ok⟩=>⟨⟨i,j,h⟩,ok⟩,fun ⟨⟨i,j,h⟩,ok⟩=>⟨i,j,h,ok⟩⟩

def earlier (a b:Coords k):Formula k:=
  either (less a.i b.i) (both (eqBit a.i b.i) (either (less a.j b.j) (both (eqBit a.j b.j) (less a.h b.h))))

theorem earlier_test (a b:Coords k) (v:Fin k→ℕ) (m:ℤ→Bool) (D:ℕ) (x y:Triple n) (ha:Names a v x) (hb:Names b v y):
    Test (earlier a b) v m D (before x y):=by
  let t:=(Test.lt a.i b.i v m D).either ((Test.eq a.i b.i v m D).both ((Test.lt a.j b.j v m D).either
    ((Test.eq a.j b.j v m D).both (Test.lt a.h b.h v m D))))
  exact t.congr (by rw [ha.1,ha.2.1,ha.2.2,hb.1,hb.2.1,hb.2.2];simp only [before,Fin.ext_iff,Fin.lt_def])

def chosen (F:File k) (c:Coords k):Formula k:=
  let a:=face k
  both (candidate F c) (negative (cube F.N (both (earlier a c.up.up.up) (candidate F.up.up.up a))))

theorem chosen_test {F:File k} {L:Input n r} {B:Support n} (R:Read F v m D L B) (c:Coords k) (t:Triple n) (at_:Names c v t):
    Test (chosen F c) v m D (firstOpen L B=some t):=by
  apply (Test.both (candidate_test R c t at_) (Test.negative (cube_test F.N _ v m D R.nval (P:=fun u=>before u t ∧ active L B u=true) ?_))).congr (found_iff L B t).symm
  intro u;exact (earlier_test _ _ _ m D u t (face_names v u) (((at_.up u.first_.val).up u.second.val).up u.third.val)).both
    (candidate_test (((R.up u.first_.val).up u.second.val).up u.third.val) (face k) u (face_names v u))

def has (F:File k):Formula k:=cube F.N (candidate F.up.up.up (face k))
theorem has_test {F:File k} {L:Input n r} {B:Support n} (R:Read F v m D L B):
    Test (has F) v m D ((firstOpen L B).isSome=true):=by
  apply (cube_test F.N _ v m D R.nval (P:=fun t=>active L B t=true)
    (fun t=>candidate_test (((R.up t.first_.val).up t.second.val).up t.third.val) _ t (face_names v t))).congr
  cases h:firstOpen L B with
  | none=>simp only [Option.isSome_none,Bool.false_eq_true,iff_false,not_exists];intro t;exact List.find?_eq_none.mp h t (member t)
  | some t=>exact ⟨fun _=>rfl,fun _=>⟨t,List.find?_some h⟩⟩

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.chosen_test
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.has_test
