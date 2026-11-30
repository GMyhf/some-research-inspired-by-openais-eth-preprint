import Paper7.AlgebraPermissionExposedSourceIncidence

/-! On the complete ordinary signed CNF, choose a variable endpoint
or a clause endpoint of a chronological edge. Both cases examine the
same original row and the exact encoded variable field. Clause names
begin after the declared variable range. -/
namespace Paper7.PermissionExposedNamedEndpoint
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedVariableTest
  PermissionExposedSourceScan PermissionExposedSourceIncidence PermissionDiagonalOrder
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages.Preparation ResidueVerdict
open scoped Classical

def number (side:Bool) (n c x:ℕ):ℕ:=if side then n+c else x
def numT (side:Bool) (n c x:Term d):Term d:=if side then n.plus c else x
theorem name_eval (side:Bool) (x c a:Term d) (v:Fin d→ℕ):
    (numT side x c a).eval v=number side (x.eval v) (c.eval v) (a.eval v):=by cases side <;>rfl
def AtName {n:ℕ} (F:CNF (Fin n)) (e:ℕ) (side:Bool) (name:ℕ):Prop:=
  ∃p:Position F,(numbering F p).val=e ∧ number side n p.1.val (owner F p).val=name
noncomputable def cell_ {n:ℕ} (F:CNF (Fin n)) (e:ℕ) (side:Bool) (name c x:ℕ):Bool:=
  if hc:c<F.length then decide (number side n c x=name ∧ Record F ⟨c,hc⟩ e x) else false

theorem union_ {n:ℕ} (F:CNF (Fin n)) (e:ℕ) (side:Bool) (name:ℕ):
    (∃c<F.length,∃x≤n,cell_ F e side name c x=true) ↔ AtName F e side name:=by
  constructor
  · rintro ⟨c,cl,x,_,yes⟩
    rw [cell_,dif_pos cl,decide_eq_true_eq] at yes
    obtain ⟨ident,j,edge,ptr⟩:=yes
    refine ⟨⟨⟨c,cl⟩,j⟩,edge,?_⟩
    exact (congrArg (number side n c) ptr).trans ident
  · rintro ⟨p,edge,ident⟩
    rcases p with ⟨c,j⟩
    let x:=F[c][j].1
    refine ⟨c.val,c.isLt,x.val,x.isLt.le,?_⟩
    rw [cell_,dif_pos c.isLt,decide_eq_true_eq]
    exact ⟨ident,j,edge,rfl⟩

def attempt (side:Bool) (B L N X name c x e b:Term d):Family d:=
  .branch (numT side X c x) name (probe B L N x c e b) (put b false)
def family (side:Bool) (B M L N X e name b:Term d):Family d:=
  scan M X b (attempt side B.up.up L.up.up N.up.up X.up.up name.up.up (realRow d) (bytePos d) e.up.up (siteDst b))

theorem computed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (raw:ℤ→Bool) (known:Known F raw)
    (side:Bool) (B M L N X e name b:Term d) (v:Fin d→ℕ)
    (bb:B.eval v=width n F.length) (mm:M.eval v=F.length) (ll:L.eval v=(write F).length) (nn:X.eval v=n)
    (cap:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (room:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v)
    (small:n≤N.eval v) (after:N.eval v≤b.eval v):
    Works (N.eval v) (family side B M L N X e name b) b v raw (decide (AtName F (e.eval v) side (name.eval v))):=by
  classical
  let hit:=cell_ F (e.eval v) side (name.eval v)
  let body_:=attempt side B.up.up L.up.up N.up.up X.up.up name.up.up (realRow d) (bytePos d) e.up.up (siteDst b)
  have results:=searched M X b (N.eval v) body_ v raw after hit (by
    intro c hm x hx
    have hc:c<F.length:=hm.trans_eq mm
    let row:Fin F.length:=⟨c,hc⟩
    let w:=values v c x
    have bv:B.up.up.eval w=width n F.length:=(coords v c x B).1.trans bb
    have lv:L.up.up.eval w=(write F).length:=(coords v c x L).1.trans ll
    have xv:X.up.up.eval w=n:=(coords v c x X).1.trans nn
    have nv:N.up.up.eval w=N.eval v:=(coords v c x N).1
    have ev:e.up.up.eval w=e.eval v:=(coords v c x e).1
    have nm:name.up.up.eval w=name.eval v:=(coords v c x name).1
    obtain ⟨_,cr,xr,br⟩:=coords v c x b
    have test:(numT side X.up.up (realRow d) (bytePos d)).eval w=number side n c x:=by rw [name_eval,xv,cr,xr]
    change Works (N.eval v) body_ (siteDst b) w raw (hit c x)
    by_cases ok:number side n c x=name.eval v
    · have eq:(numT side X.up.up (realRow d) (bytePos d)).eval w=name.up.up.eval w:=test.trans (ok.trans nm.symm)
      have proof_:=row_ F three raw known B.up.up L.up.up N.up.up (bytePos d) (realRow d) e.up.up (siteDst b) w row bv lv cr
        (by rwa [(coords v c x L).1,nv]) (by rwa [(coords v c x L).1,(coords v c x B).1,nv])
        (by rw [xr,nv];omega) (by rw [br,nv];omega)
      rw [ev,xr,nv] at proof_
      intro m mem
      simpa only [body_,attempt,Family.rows,if_pos eq,hit,cell_,dif_pos hc,ok,true_and] using proof_ m mem
    · have ne:(numT side X.up.up (realRow d) (bytePos d)).eval w≠name.up.up.eval w:=fun h=>ok (test.symm.trans (h.trans nm))
      intro m mem
      simpa only [body_,attempt,Family.rows,if_neg ne,hit,cell_,dif_pos hc,ok,false_and,decide_false] using
        (constant (N.eval v) (siteDst b) w raw false m mem))
  have eq:decide (∃c<M.eval v,∃x≤X.eval v,hit c x=true)=decide (AtName F (e.eval v) side (name.eval v)):=by
    rw [mm,nn];apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,decide_eq_true_eq];exact union_ F _ _ _
  exact eq ▸ results

#print axioms computed
end Paper7.PermissionExposedNamedEndpoint
