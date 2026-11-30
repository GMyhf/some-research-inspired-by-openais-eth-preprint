import Paper7.MainUniformTupleTerms

/-! Every physically visited rank is identified with the corresponding
original first/second-pass row. This also handles unreachable words and
empty measurement or variable groups. -/
noncomputable section
namespace Paper7.MainUniform.TupleTerms.Run
open Postfix JetCompilation JetTerms Scope TupleScan ScanLayout GroupTerms MainGroups MainMeasurements MainScan Polynomial
open scoped Polynomial BigOperators
variable {S:Type} [CommRing S] [Algebra ℚ S]
def L (p:Run):Layout (Fin p.base.c.V) (Fin p.base.c.F):=layout p.base.c p.base.lo p.base.k p.base.t
def factors (p:Run) (x:ℕ→S):=groupValue p.L (ScanLayout.rows p.base.c p.base.lo p.base.k MainLayout.node)
  (MainLayout.node p.base.t) p.d.formula (p.d.weight x) p.T
def mu (p:Run):=measure p.L.C p.L.D p.L.norm
def allowed (p:Run):=fixed p.L p.base.E
def fval (p:Run) (x:ℕ→S) (y:p.base.m.Tag):S[X]:=(tupleScan p.L.order p.mu p.allowed (p.factors x) y).1
def answer (p:Run) (x:ℕ→S):S[X]:=scan p.L (ScanLayout.rows p.base.c p.base.lo p.base.k MainLayout.node)
  (MainLayout.node p.base.t) p.d.formula (p.d.weight x) p.base.E p.T
theorem zero_coeff (p:Run) (x:ℕ→S):Same p.d.J (meaning p.d.W x p.zero) 0:=by
  simpa only [Int.cast_zero,map_zero] using scalar_eval (J:=p.d.J) p.d.W 0 x p.width (by decide)
theorem one_coeff (p:Run) (x:ℕ→S):Same p.d.J (meaning p.d.W x p.one) 1:=by
  simpa only [Int.cast_one,map_one] using scalar_eval (J:=p.d.J) p.d.W 1 x p.width (by decide)

theorem exists_rep (p:Run) (a:Fin p.base.total):
    (p.query a).ready=true↔∀g,(first p.L.order p.mu (p.query a).tag g).1.isSome:=by
  change decide (∀g,0<FilterRank.firstCode ((p.query a).group g).hit)=true ↔ _
  rw [decide_eq_true_eq];apply forall_congr';intro g
  let h:=(p.query a).group g
  have first_:h.winner.map h.assignment=(first p.L.order p.mu (p.query a).tag g).1:=h.first_pass _ rfl
  rw [←first_]
  change 0<h.winner.elim 0 (fun i=>i.val+1) ↔ (h.winner.map h.assignment).isSome=true
  cases h.winner <;>simp

theorem flags (p:Run) (a:Fin p.base.total) (g:Fin p.base.c.r) (i:Fin ((p.query a).group g).total) (ready:(p.query a).ready=true):
    (p.row a g i).a.used=true↔p.mu g (((p.query a).group g).assignment i)=(p.query a).tag g ∧
      ((p.query a).group g).assignment i∈p.allowed g:=by
  let h:=(p.query a).group g
  change ((p.query a).ready && (h.hit i && h.fixed_ i))=true ↔ _
  rw [ready,h.measured ((p.query a).tag g) rfl i]
  simp only [Bool.true_and,Bool.and_eq_true,decide_eq_true_eq,ScanTests.Group.fixed_]
  rfl

def orderOf (n:ℕ):Fin (2^n)≃Finset (Fin n):=Equiv.ofBijective (subset n)
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨subset_injective n,by simp⟩)

theorem group_coeff (p:Run) (x:ℕ→S) (a:Fin p.base.total) (g:Fin p.base.c.r) (ready:(p.query a).ready=true):
    Same p.d.J (meaning p.d.W x (p.group a g))
      (second p.L.order p.mu p.allowed (p.factors x) (p.query a).tag (p.query a).rep g).1:=by
  let q:=p.query a;let h:=q.group g
  let addend:=fun i:Fin h.total=>if (p.row a g i).a.used then (p.row a g i).localValue x else 0
  have result:=folded_sum p.d.W x p.zero (fun i:Fin h.total=>(p.row a g i).term_) addend (p.zero_coeff x) (fun i=>(p.row a g i).exact x)
  apply result.trans
  suffices eq_:(∑i,addend i)=(second p.L.order p.mu p.allowed (p.factors x) q.tag q.rep g).1 by rw [eq_];intro k;rfl
  rw [second,accumulate_value _ _ _ (p.L.order g).nodup,rows_all,Finset.sum_filter]
  simp only [decide_eq_true_eq]
  let F:=fun u:Finset (Fin h.h)=>if p.mu g u=q.tag g ∧ u∈p.allowed g then p.factors x g (Function.update q.rep g u) else 0
  change (∑i,addend i)=∑u,F u
  rw [←(orderOf h.h).sum_comp F];apply Finset.sum_congr rfl;intro i _
  change (if (p.row a g i).a.used then (p.row a g i).localValue x else 0)=
    (if p.mu g (h.assignment i)=q.tag g ∧ h.assignment i∈p.allowed g then p.factors x g (Function.update q.rep g (h.assignment i)) else 0)
  by_cases yes:(p.row a g i).a.used=true
  · rw [if_pos yes,if_pos ((p.flags a g i ready).mp yes)]
    exact congrArg (p.factors x g) (p.row a g i).a.as_update
  · rw [if_neg yes,if_neg (fun ok=>yes ((p.flags a g i ready).mpr ok))]

theorem tuple_coeff (p:Run) (x:ℕ→S) (a:Fin p.base.total):
    Same p.d.J (meaning p.d.W x (p.tuple a)) (p.fval x (p.query a).tag):=by
  let q:=p.query a
  unfold tuple fval tupleScan;dsimp only
  by_cases ready:(p.query a).ready=true
  · have all_:∀g,(first p.L.order p.mu q.tag g).1.isSome:=(p.exists_rep a).mp ready
    rw [if_pos ready,dif_pos all_]
    have name:(fun g=>(first p.L.order p.mu q.tag g).1.get (all_ g))=q.rep:=by
      funext g;exact Option.get_of_eq_some (all_ g) (q.winning ready g)
    rw [name]
    exact folded_product _ _ _ _ _ (p.one_coeff x) (fun g=>p.group_coeff x a g ready)
  · have bad_:=fun yes=>ready ((p.exists_rep a).mpr yes)
    rw [if_neg ready,dif_neg bad_];exact p.zero_coeff x

theorem exact (p:Run) (x:ℕ→S):Same p.d.J (meaning p.d.W x p.term_) (p.answer x):=by
  have all_:=folded_sum p.d.W x p.zero p.tuple (fun a=>p.fval x (p.query a).tag) (p.zero_coeff x) (p.tuple_coeff x)
  have e:(∑a:Fin p.base.total,p.fval x (p.query a).tag)=p.answer x:=(p.base.m.order.sum_comp (p.fval x))
  rwa [←e]
theorem valid_ (B m:ℕ) (p:Run) (ports:∀v bit,LeafOK B p.d.W m (p.d.marker v bit)):valid B p.d.W m p.term_:=by
  have z:valid B p.d.W m p.zero:=scalar_ok _ _ _ p.width 0
  have u:valid B p.d.W m p.one:=scalar_ok _ _ _ p.width 1
  apply fold_ok _ _ _ _ _ _ z
  intro e he;obtain ⟨a,rfl⟩:=List.mem_ofFn.mp he
  unfold tuple;split
  · apply fold_ok _ _ _ _ _ _ u;intro f hf;obtain ⟨g,rfl⟩:=List.mem_ofFn.mp hf
    apply fold_ok _ _ _ _ _ _ z;intro t ht;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ht
    exact (p.row a g i).all_valid B m ports
  · exact z
end Paper7.MainUniform.TupleTerms.Run
#print axioms Paper7.MainUniform.TupleTerms.Run.exact
#print axioms Paper7.MainUniform.TupleTerms.Run.valid_
