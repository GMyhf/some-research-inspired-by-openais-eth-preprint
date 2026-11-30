import Paper7.MainUniformGroupTerms

/-! Execution of all clause and owner-marker arithmetic for an accepted
second-pass row of the true representative tuple. -/
noncomputable section
namespace Paper7.MainUniform.GroupTerms.Work
open Postfix JetCompilation JetTerms Scope RowTerm TupleScan ScanLayout MainGroups MainMeasurements Polynomial
open scoped BigOperators Polynomial
variable {S:Type} [CommRing S] [Algebra ℚ S]

def localValue (p:Work) (x:ℕ→S):S[X]:=groupValue (layout p.c p.a.q.p.lo p.a.q.p.k p.a.q.p.t)
  (ScanLayout.rows p.c p.a.q.p.lo p.a.q.p.k MainLayout.node) (MainLayout.node p.a.q.p.t) p.d.formula
  (p.d.weight x) p.T p.a.g p.a.assignment

theorem group_eval (p:Work) (x:ℕ→S):Same p.d.J (meaning p.d.W x p.group) (p.localValue x):=by
  let factors:=fun f:Fin p.c.F=>MvPolynomial.eval₂Hom C (fun i:Occ p.c f=>p.val (S:=S) i.val) (p.d.formula f)
  let v:=fun w:Fin p.c.V=>if p.c.vgroup w p.a.q.p.t=p.a.g then C (p.d.weight x w (decide (w∈p.a.global))) else 1
  let h:=fun f:Fin p.c.F=>if p.c.fgroup f p.a.q.p.t=p.a.g then factors f else 1
  have vm (w:Fin p.c.V):Same p.d.J (meaning p.d.W x (p.marker w)) (v w):=by
    unfold marker v;split
    · exact embed_eval _ _ _ p.width
    · exact p.one_eval x
  have fm (f:Fin p.c.F):Same p.d.J (meaning p.d.W x (p.owned f)) (h f):=by
    unfold owned h;split
    · exact p.factor_eval x f
    · exact p.one_eval x
  have out:Same p.d.J (meaning p.d.W x p.group) ((∏w,v w)*(∏f,h f)):=
    (folded_product _ _ _ _ v (p.one_eval x) vm).mul (folded_product _ _ _ _ h (p.one_eval x) fm)
  apply out.trans
  suffices eq_:((∏w,v w)*(∏f,h f))=p.localValue x by rw [eq_];intro j;rfl 
  unfold v h localValue groupValue;rw [primary_product,←Finset.prod_filter]
  congr 1
  apply Finset.prod_congr rfl;intro f _
  unfold factors
  have same:(fun i:Occ p.c f=>p.val (S:=S) i.val)=(fun i=>MainGroups.argument
      (ScanLayout.rows p.c p.a.q.p.lo p.a.q.p.k MainLayout.node) (MainLayout.node p.a.q.p.t) p.a.global p.T ⟨f,i⟩):=
    funext (fun i=>p.argument f i)
  rw [same];rfl

theorem exact (p:Work) (x:ℕ→S):Same p.d.J (meaning p.d.W x p.term_) (if p.a.used then p.localValue x else 0):=by
  unfold term_;split
  · exact p.group_eval x
  · exact p.zero_eval x

theorem all_valid (B m:ℕ) (p:Work) (ports:∀v b,LeafOK B p.d.W m (p.d.marker v b)):valid B p.d.W m p.term_:=by
  have unit:valid B p.d.W m p.unit:=scalar_ok _ _ _ p.width 1
  have lit (i:Fin p.c.I):valid B p.d.W m (p.reject i):=by
    unfold reject;split
    · exact complement_ok _ _ _ p.width _ ((p.axis i).good B m)
    · exact (p.axis i).good B m
  have fac (f:Fin p.c.F):valid B p.d.W m (p.owned f):=by
    unfold owned;split
    · apply complement_ok _ _ _ p.width
      apply fold_ok _ _ _ _ _ _ unit;intro e he
      obtain ⟨i,eq_⟩:=List.mem_ofFn.mp he;subst e;split
      · exact lit i
      · exact unit
    · exact unit
  have var (v:Fin p.c.V):valid B p.d.W m (p.marker v):=by
    unfold marker;split
    · exact embed_ok _ _ _ p.width _ (ports _ _)
    · exact unit
  unfold term_;split
  · constructor
    · apply fold_ok _ _ _ _ _ _ unit
      intro x h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact var i
    · apply fold_ok _ _ _ _ _ _ unit
      intro x h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact fac i
  · exact scalar_ok _ _ _ p.width 0
end Paper7.MainUniform.GroupTerms.Work
#print axioms Paper7.MainUniform.GroupTerms.Work.exact
#print axioms Paper7.MainUniform.GroupTerms.Work.all_valid
