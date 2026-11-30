import Paper7.AlgebraPermissionExposedVariableSlots

/-! Bounded scans of all real clause addresses recover the declared
variable incidence from the original pointer bits. The circuit which
prints each verdict uses the same immutable input and cursor table. -/
namespace Paper7.PermissionExposedSourceScan
open DefinitionalCNF PermissionIndexedFile PermissionExposedInputFile PermissionExposedInputCursor
  PermissionExposedVariableTest PermissionExposedVariableSlots CNFCloning
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages.Preparation ResidueVerdict
open scoped Classical

def scan (M L b:Term d) (A:Family (d+2)):Family d:=
  any M b (any (next L.up) (next b.up) A)
def siteDst (b:Term d):Term (d+2):=next (next b.up).up
def realRow (d:ℕ):Term (d+2):=(ResidueSlices.index d).up
def bytePos (d:ℕ):Term (d+2):=ResidueSlices.index (d+1)
def values (v:Fin d→ℕ) (c s:ℕ):=extend (extend v c) s

theorem coords (v:Fin d→ℕ) (c s:ℕ) (t:Term d):
    t.up.up.eval (values v c s)=t.eval v ∧ (realRow d).eval (values v c s)=c ∧
    (bytePos d).eval (values v c s)=s ∧ (siteDst t).eval (values v c s)=t.eval v+2:=by
  refine ⟨(Term.lifted ..).trans (Term.lifted ..),?_,?_,?_⟩
  · change (ResidueSlices.index d).up.eval (extend (extend v c) s)=c
    rw [Term.lifted];simp only [ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  · simp only [values,bytePos,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  · change (ResidueVerdict.next t.up).up.eval (extend (extend v c) s)+1=t.eval v+2
    rw [Term.lifted];change t.up.eval (extend v c)+1+1=t.eval v+2;rw [Term.lifted]

theorem searched (M L b:Term d) (N:ℕ) (A:Family (d+2)) (v:Fin d→ℕ) (raw:ℤ→Bool)
    (fits:N≤b.eval v) (hit:ℕ→ℕ→Bool)
    (correct:∀c<M.eval v,∀s≤L.eval v,Works N A (siteDst b) (values v c s) raw (hit c s)):
    Works N (scan M L b A) b v raw (decide (∃c<M.eval v,∃s≤L.eval v,hit c s=true)):=by
  let rowBit:=fun c=>(List.range (L.eval v+1)).any (hit c)
  have outer:=alternatives N M b v raw fits (any (next L.up) (next b.up) A) rowBit (by
    intro c hc
    have after:N≤(next b.up).eval (extend v c):=by change N≤b.up.eval (extend v c)+1;rw [Term.lifted];omega
    have len:(next L.up).eval (extend v c)=L.eval v+1:=by change L.up.eval (extend v c)+1=_;rw [Term.lifted]
    have inner:=alternatives N (next L.up) (next b.up) (extend v c) raw after A (hit c) (by
      intro s hs;exact correct c hc s (by rw [len] at hs;omega))
    rwa [len] at inner)
  have eq:((List.range (M.eval v)).any rowBit)=decide (∃c<M.eval v,∃s≤L.eval v,hit c s=true):=by
    apply Bool.eq_iff_iff.mpr
    simp only [rowBit,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq]
  exact eq ▸ outer

def declared (B M L N var b:Term d):Family d:=
  scan M L b (casesOf B.up.up L.up.up N.up.up var.up.up (realRow d) (bytePos d) (siteDst b) slots)

noncomputable def cell {n:ℕ} (F:CNF (Fin n)) (v c s:ℕ):Bool:=
  if hc:c<F.length then decide (Occurs F ⟨c,hc⟩ s v) else false

theorem used {n:ℕ} (F:CNF (Fin n)) (a:Fin n):
    (∃c<F.length,∃s≤(write F).length,cell F a.val c s=true) ↔ a∈Set.range (owner F):=by
  constructor
  · rintro ⟨c,hc,s,_,yes⟩
    rw [cell,dif_pos hc,decide_eq_true_eq] at yes
    obtain ⟨_,j,owns⟩:=yes
    exact ⟨⟨⟨c,hc⟩,j⟩,Fin.ext owns⟩
  · rintro ⟨⟨c,j⟩,eq⟩
    refine ⟨c.val,c.isLt,start F c.val,?_,?_⟩
    · have bound:=room F c;omega
    · rw [cell,dif_pos c.isLt,decide_eq_true_eq]
      exact ⟨rfl,j,congrArg Fin.val eq⟩

theorem computed {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (raw:ℤ→Bool) (known:Known F raw)
    (B M L N var b:Term d) (v:Fin d→ℕ) (a:Fin n) (bb:B.eval v=width n F.length)
    (mm:M.eval v=F.length) (ll:L.eval v=(write F).length) (vv:var.eval v=a.val)
    (cap:L.eval v+(F.length+1)*(L.eval v+1)≤N.eval v) (buf:L.eval v+4+3*(B.eval v+1)+1+B.eval v≤N.eval v)
    (small:var.eval v≤N.eval v) (after:N.eval v≤b.eval v):
    Works (N.eval v) (declared B M L N var b) b v raw (decide (a∈Set.range (owner F))):=by
  have proof_:=searched M L b (N.eval v) _ v raw after (cell F a.val) (by
    intro k hk s hs
    let r:Fin F.length:=⟨k,hk.trans_eq mm⟩
    let e:=values v k s
    have av:var.up.up.eval e=a.val:=(coords v k s var).1.trans vv
    have bv:B.up.up.eval e=width n F.length:=(coords v k s B).1.trans bb
    have lv:L.up.up.eval e=(write F).length:=(coords v k s L).1.trans ll
    have nv:N.up.up.eval e=N.eval v:=(coords v k s N).1
    obtain ⟨_,cr,sp,ap⟩:=coords v k s b
    have outcome:=all_ F raw known B.up.up L.up.up N.up.up var.up.up (realRow d) (bytePos d) e r bv lv cr
      (by rw [sp,(coords v k s L).1];exact hs) (by rwa [nv,(coords v k s L).1])
      (by rwa [nv,(coords v k s L).1,(coords v k s B).1]) (by rwa [nv,(coords v k s var).1])
      slots (siteDst b) (by rw [ap,nv];omega)
    rw [semantics F three,sp,av,nv] at outcome
    rw [cell,dif_pos r.isLt];exact outcome)
  have e:(decide (∃c<M.eval v,∃s≤L.eval v,cell F a.val c s=true))=decide (a∈Set.range (owner F)):=by
    rw [mm,ll];exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq];exact used F a)
  exact e ▸ proof_

#print axioms computed
end Paper7.PermissionExposedSourceScan
