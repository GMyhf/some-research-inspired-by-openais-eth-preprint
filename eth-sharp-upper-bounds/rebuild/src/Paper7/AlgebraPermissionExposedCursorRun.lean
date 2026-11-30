import Paper7.AlgebraPermissionExposedInputCursor

/-! One ordinary fixed row family computes all clause boundaries, in
the source order of the actual variable-width pointer file. No list of
row lengths, source offsets or decoded variable identifiers is supplied. -/
namespace Paper7.PermissionExposedCursorRun
open DefinitionalCNF PermissionIndexedFile PermissionExposedInputFile PermissionExposedInputCursor
  PermissionExposedPackingFormula WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter

theorem picked {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (c:Fin F.length) (j:ℕ)
    (hj:j≤(write F).length) (B L i addr:Term d) (v:Fin d→ℕ) (bb:B.eval v=width n F.length)
    (ll:L.eval v=(write F).length) (ii:i.eval v=c.val+1) (jj:addr.eval v=j):
    Means (choices B L i addr) v (ref_ F (NativeBinary.memory (write F))) (site (write F).length (c.val+1) j) (j=start F (c.val+1)):=by
  have hit (w:Fin 4):=earlier F c j w.val hj B L i addr v bb ll ii jj
  constructor
  · apply (Formula.one_safe ..).mpr;intro f mem
    obtain ⟨w,_,rfl⟩:=List.mem_map.mp mem;exact (hit w).1
  · rw [choices,Formula.one_value,List.any_eq_true]
    constructor
    · rintro ⟨f,mem,good⟩
      obtain ⟨w,_,rfl⟩:=List.mem_map.mp mem;exact ((hit w).2.mp good).1
    · intro yes
      let w:Fin 4:=⟨F[c].length,by have z:=three F[c] (List.getElem_mem c.isLt);omega⟩
      exact ⟨_,List.mem_map.mpr ⟨w,List.mem_finRange _,rfl⟩,(hit w).2.mpr ⟨yes,rfl⟩⟩

def Bt:Term 3:=.var 0
def countT:Term 3:=.var 1
def sizeT:Term 3:=.var 2
def g:Cuboid.Grid 3:=⟨sizeT,countT.plus (.constant 1),.constant 1,sizeT.plus (.constant 1)⟩
def expr:Formula 6:=body Bt.up.up.up sizeT.up.up.up (Cuboid.tick 3) (Cuboid.column 3)
def stopT:Term 3:=sizeT.plus ((countT.plus (.constant 1)).times (sizeT.plus (.constant 1)))
def family:Family 3:=(Cuboid.table g expr).compile stopT

theorem computed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (v:Fin 3→ℕ)
    (dims:v 0=width n F.length ∧ v 1=F.length ∧ v 2=(write F).length):
    let m:=NativeBinary.memory (write F);let L:=(write F).length
    let out:=rows 0 m (family.rows v)
    (∀i≤F.length,∀j≤L,out (site L i j)=decide (j=start F i)) ∧ agree L out m:=by
  obtain ⟨bb,cc,ll⟩:=dims
  let m:=NativeBinary.memory (write F);let L:=(write F).length;let refm:=ref_ F m
  have cap:g.base.eval v+g.times.eval v*(g.levels.eval v*g.width.eval v)≤stopT.eval v:=by
    simp only [g,stopT,Term.plus,Term.times_value,Term.eval,Bin.eval,Nat.one_mul,le_rfl]
  have initial:agree (g.base.eval v) m refm:=by change agree (v 2) m refm;rw [ll];exact on_source F m
  have correct:=Cuboid.memory g expr v stopT m refm cap initial (by
    intro i hi h hh j hj
    have hi':i≤F.length:=by change i<v 1+1 at hi;omega
    have hh':h=0:=by change h<1 at hh;omega
    have hj':j≤L:=by change j<v 2+1 at hj;dsimp [L];omega
    subst h
    let e:=Cuboid.env v i 0 j
    have bval:Bt.up.up.up.eval e=width n F.length:=(Cuboid.raised Bt v i 0 j).trans bb
    have lval:sizeT.up.up.up.eval e=L:=(Cuboid.raised sizeT v i 0 j).trans ll
    obtain ⟨iv,_,jv⟩:=Cuboid.selections v i 0 j
    have y:Means expr e refm (site L i j) (j=start F i):=by
      cases i with
      | zero=>
        apply PermissionExposedPackingFormula.if_true _ _ _ _ iv
        apply equal (eq_checked _ _ _ _ _)
        rw [jv,start_zero]
        simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,bval]
      | succ k=>
        let c:Fin F.length:=⟨k,by omega⟩
        apply PermissionExposedPackingFormula.if_false _ _ _ _ (by change (Cuboid.tick 3).eval e≠0;exact fun z=>Nat.succ_ne_zero k (iv.symm.trans z))
        exact picked F three c j hj' _ _ _ _ e bval lval iv jv
    have loc:Cuboid.index (g.base.eval v) (g.levels.eval v) (g.width.eval v) i 0 j=site L i j:=by
      change Cuboid.index (v 2) 1 (v 2+1) i 0 j=site L i j;rw [ll];rfl
    rw [loc]
    refine ⟨y.1,?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [show refm (site L i j)=_ from on_cell F m i j hj',decide_eq_true_eq];exact y.2)
  have bound:g.base.eval v+g.times.eval v*(g.levels.eval v*g.width.eval v)=L+(F.length+1)*(1*(L+1)):=by
    change v 2+(v 1+1)*(1*(v 2+1))=_;rw [ll,cc]
  rw [bound] at correct
  constructor
  · intro i hi j hj
    exact (correct _ (Cuboid.inside L (F.length+1) 1 (L+1) i 0 j (by omega) (by decide) (by omega))).trans (on_cell F m i j hj)
  · intro i hi;exact (correct _ (hi.trans_le (Nat.le_add_right ..))).trans (on_source F m _ hi).symm

#print axioms computed
end Paper7.PermissionExposedCursorRun
