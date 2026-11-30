import Paper7.AlgebraPermissionExposedNamedEndpoint
import Paper7.AlgebraPermissionExposedGreedyGeometry

/-! The exposed first-fit table receives its precise residue-class
bit from the original compact file. Euclidean division is implemented
by scanning all possible public quotients; no bucket or endpoint list
is supplied to the program. -/
namespace Paper7.PermissionExposedBucketEndpoint
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedVariableTest
  PermissionExposedNamedEndpoint PermissionExposedFirstFit PermissionDiagonalOrder
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages.Preparation ResidueVerdict
open scoped Classical

def ids (n:ℕ):Fin n≃Fin (Fintype.card (Fin n)):=finCongr (Fintype.card_fin n).symm
def node {n:ℕ} (F:CNF (Fin n)) (i:Fin (total F)) (a:Bool):ℕ:=
  let p:=(numbering F).symm i
  number a n p.1.val (CNFCloning.owner F p).val
def endpoint {n q:ℕ} [NeZero q] (F:CNF (Fin n)):ℕ→Pair q:=
  ends (PermissionExposedGreedyGeometry.sourceOwner F (ids n))

theorem actual {n:ℕ} (F:CNF (Fin n)) (i:Fin (total F)) (a:Bool):
    (PermissionExposedGreedyGeometry.sourceOwner F (ids n) (i,a)).val=node F i a:=by
  cases a
  · rfl
  · change Fintype.card (Fin n)+((numbering F).symm i).1.val=n+((numbering F).symm i).1.val
    rw [Fintype.card_fin]

theorem named {n:ℕ} (F:CNF (Fin n)) (i:Fin (total F)) (a:Bool) (z:ℕ):
    AtName F i.val a z ↔ node F i a=z:=by
  constructor
  · rintro ⟨p,eq,where_⟩
    have same:p=(numbering F).symm i:=(numbering F).eq_symm_apply.mpr (Fin.ext eq)
    subst p;exact where_
  · intro match_;exact ⟨(numbering F).symm i,congrArg Fin.val ((numbering F).apply_symm_apply i),match_⟩

theorem inside {n:ℕ} (F:CNF (Fin n)) (i:Fin (total F)) (a:Bool):node F i a<n+F.length:=by
  have size_:=((PermissionExposedGreedyGeometry.sourceOwner F (ids n) (i,a)).isLt)
  rw [actual,PermissionExposedGeometry.s,Fintype.card_fin] at size_;exact size_

theorem remainder {n q:ℕ} [NeZero q] (F:CNF (Fin n)) (i:Fin (total F)) (a:Bool) (r:Fin q):
    (∃t<n+F.length+1,AtName F i.val a (r.val+q*t)) ↔ r=PermissionExposedFirstFit.owner (endpoint (q:=q) F i.val) a:=by
  have val_:(PermissionExposedFirstFit.owner (endpoint (q:=q) F i.val) a).val=node F i a%q:=by
    rw [endpoint,actual_owner];change (PermissionExposedGreedyGeometry.sourceOwner F (ids n) (i,a)).val%q=_;rw [actual]
  constructor
  · rintro ⟨t,_,chosen⟩
    apply Fin.ext;rw [val_,(named F i a _).mp chosen,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.isLt]
  · intro chosen
    have eq_:r.val=node F i a%q:=(congrArg Fin.val chosen).trans val_
    refine ⟨node F i a/q,?_,(named F i a _).mpr ?_⟩
    · have bound:=inside F i a;have le_:=Nat.div_le_self (node F i a) q;omega
    · rw [eq_,Nat.mod_add_div]

def addressT (q r:Term d):Term (d+1):=r.up.plus (q.up.times (ResidueSlices.index d))
def bins (side:Bool) (B M L N X e q r b:Term d):Family d:=
  any (next (X.plus M)) b (PermissionExposedNamedEndpoint.family side B.up M.up L.up N.up X.up e.up (addressT q r) (next b.up))

theorem address (q r:Term d) (v:Fin d→ℕ) (j:ℕ):
    (addressT q r).eval (extend v j)=r.eval v+q.eval v*j:=by
  simp only [addressT,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last]

theorem computed {n q:ℕ} [NeZero q] (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (raw:ℤ→Bool) (known:Known F raw)
    (side:Bool) (B M L N X e Q r b:Term d) (v:Fin d→ℕ) (i:Fin (total F)) (j:Fin q)
    (bb:B.eval v=width n F.length) (mm:M.eval v=F.length) (ll:L.eval v=(write F).length) (nn:X.eval v=n)
    (ii:e.eval v=i.val) (qq:Q.eval v=q) (rr:r.eval v=j.val)
    (cap:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v)
    (small:n≤N.eval v) (after:N.eval v≤b.eval v):
    Works (N.eval v) (bins side B M L N X e Q r b) b v raw
      (decide (j=PermissionExposedFirstFit.owner (endpoint (q:=q) F i.val) side)):=by
  classical
  let hit:=fun t:ℕ=>decide (AtName F i.val side (j.val+q*t))
  let t:=next (X.plus M)
  have ticks:t.eval v=n+F.length+1:=by change X.eval v+M.eval v+1=_;rw [nn,mm]
  let body_:=PermissionExposedNamedEndpoint.family side B.up M.up L.up N.up X.up e.up (addressT Q r) (next b.up)
  have z:=alternatives (N.eval v) t b v raw after body_ hit (by
    intro m _
    let w:=extend v m
    have phase:=PermissionExposedNamedEndpoint.computed F three raw known side B.up M.up L.up N.up X.up e.up (addressT Q r) (next b.up) w
      ((Term.lifted ..).trans bb) ((Term.lifted ..).trans mm) ((Term.lifted ..).trans ll) ((Term.lifted ..).trans nn)
      (by simpa only [w,Term.lifted] using cap) (by simpa only [w,Term.lifted] using room)
      (by simpa only [w,Term.lifted] using small) (by change N.up.eval w≤b.up.eval w+1;rw [Term.lifted,Term.lifted];omega)
    simpa only [body_,w,Term.lifted,ii,address,qq,rr,hit] using phase)
  have yes:(List.range (t.eval v)).any hit=decide (j=PermissionExposedFirstFit.owner (endpoint (q:=q) F i.val) side):=by
    apply Bool.eq_iff_iff.mpr
    simp only [ticks,hit,List.any_eq_true,List.mem_range,decide_eq_true_eq]
    exact remainder F i side j
  exact yes ▸ z

#print axioms remainder
#print axioms computed
end Paper7.PermissionExposedBucketEndpoint
