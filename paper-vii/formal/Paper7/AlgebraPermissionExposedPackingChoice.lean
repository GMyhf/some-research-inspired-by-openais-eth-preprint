import Paper7.AlgebraPermissionExposedPackingReads

/-! A real bounded OR over input endpoint bits detects a full column.
The next physical row reads those flags, and no other source or
certificate, to identify the unique least free column. -/
namespace Paper7.PermissionExposedPackingChoice
open PermissionExposedFirstFit PermissionExposedPackingBits PermissionExposedPackingCode
  PermissionExposedPackingFormula PermissionExposedPackingReads
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
variable {q:ℕ} [NeZero q]

def idx (q:ℕ) [NeZero q] (j:ℕ):Fin q:=⟨j%q,Nat.mod_lt _ (NeZero.pos q)⟩
theorem at_idx {j:ℕ} (hj:j<q):(idx q j).val=j:=Nat.mod_eq_of_lt hj
theorem all_buckets (P:Fin q→Prop):
    (∃j<q,P (idx q j)) ↔ ∃r:Fin q,P r:=by
  constructor
  · rintro ⟨j,_,p⟩;exact ⟨_,p⟩
  · rintro ⟨r,p⟩;refine ⟨r.val,r.isLt,?_⟩
    have eq:idx q r.val=r:=Fin.ext (at_idx r.isLt)
    rwa [eq]
theorem smaller (P:Fin q→Prop) (c:Fin q):
    (∃j<c.val,P (idx q j)) ↔ ∃r:Fin q,r<c ∧ P r:=by
  constructor
  · rintro ⟨j,h,p⟩;exact ⟨_,show (idx q j).val<c.val from (at_idx (h.trans c.isLt)).trans_lt h,p⟩
  · rintro ⟨r,h,p⟩;refine ⟨r.val,h,?_⟩
    have eq:idx q r.val=r:=Fin.ext (at_idx r.isLt)
    rwa [eq]

theorem fit (p:Params (Term d)) (v:Fin d→ℕ) (x b R i:ℕ) (spec:pvals p v=⟨x,b,q,R,i⟩)
    (es:ℕ→Pair q) (m:ℤ→Bool) (reserve:2≤R) (readable:x+(2*i+2)*q≤b) (src:Source x i es m)
    (c:Fin q) (t:ℕ) (col:Term d) (cv:col.eval v=c.val):
    Means (fitF p col) v (model m b R es) (place b q R i 0 c t) (fits R (state R es i) (es i) c):=by
  let z:=liftP p
  let row:Term (d+1):=.var (Fin.last d)
  let cond:=fun r:Fin q=>(r=(es i).1 ∨ r=(es i).2) ∧ R-2<state R es i r c
  have qq:p.q.eval v=q:=congrArg Params.q spec
  have check:=any_ p.q (Formula.binary (· && ·) (Formula.binary (· || ·) (endF z 0 row) (endF z 1 row))
    (occupancy z row col.up (prev_ z.cap 2))) v (model m b R es) (place b q R i 0 c t) (fun j=>cond (idx q j)) (by
      intro j hj;rw [qq] at hj
      let w:=extend v j
      have sp:pvals z w=⟨x,b,q,R,i⟩:=(lifting p v j).trans spec
      have rv:row.eval w=(idx q j).val:=by simpa only [row,w,Term.eval,extend,Fin.lastCases_last] using (at_idx hj).symm
      have cap:z.cap.eval w=R:=congrArg Params.cap sp
      have lo:=before_base b q R i 0 c.val t
      exact both _ _
        (either _ _ (endpoint z w x b R i _ sp es m readable src lo false _ row rv)
          (endpoint z w x b R i _ sp es m readable src lo true _ row rv))
        (old_load z w x b R i sp es m _ c (R-2) 0 c.val t (by omega) row col.up (prev_ z.cap 2) rv
          ((Term.lifted col v j).trans cv) (by change z.cap.eval w-2=R-2;rw [cap])))
  apply equal (negative _ check)
  rw [qq,all_buckets cond]
  exact (room_bit R reserve (state R es i) (es i) c).symm

theorem pick (p:Params (Term d)) (v:Fin d→ℕ) (x b R i:ℕ) (spec:pvals p v=⟨x,b,q,R,i⟩)
    (es:ℕ→Pair q) (m:ℤ→Bool) (rpos:0<R) (c:Fin q) (t:ℕ) (col:Term d) (cv:col.eval v=c.val)
    (room:∃u,fits R (state R es i) (es i) u):
    Means (pickF p col) v (model m b R es) (place b q R i 1 c t) (c=color R es i):=by
  let P:=fun u:Fin q=>fits R (state R es i) (es i) u
  let z:=liftP p;let jterm:Term (d+1):=.var (Fin.last d)
  have find:=any_ col (good z jterm) v (model m b R es) (place b q R i 1 c t) (fun j=>P (idx q j)) (by
    intro j hj
    have h:j<q:=(hj.trans_eq cv).trans c.isLt
    apply first_row z (extend v j) x b R i ((lifting p v j).trans spec) es m rpos (idx q j) 1 c.val t (by decide)
    simpa only [jterm,Term.eval,extend,Fin.lastCases_last] using (at_idx h).symm)
  apply equal (both _ _ (first_row p v x b R i spec es m rpos c 1 c.val t (by decide) col cv) (negative _ find))
  rw [cv,smaller P c]
  exact (first_bit R (state R es i) (es i) c room).symm

#print axioms fit
#print axioms pick
end Paper7.PermissionExposedPackingChoice
