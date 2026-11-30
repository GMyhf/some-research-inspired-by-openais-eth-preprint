import Paper7.GlobalParitySourceLogic

/-! The original owner, polarity, immediate neighbors on the same lane,
and clause membership are all tests on the signed source bytes. -/
namespace Paper7.GlobalParitySourceLanes
open DefinitionalCNF PermissionDiagonalOrder GlobalParityHamiltonianSource GlobalParityHamiltonianGraph GlobalParitySourceLogic
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
def lt_ (x y:Term d):Query d:=.pure_ (.neg (.eq (y.minus x) (.constant 0)))
theorem lt_ok (F:CNF (Fin n)) (x y:Term d) (v:Fin d→ℕ):(lt_ x y).holds F v↔x.eval v<y.eval v:=by
  change (¬y.eval v-x.eval v=0) ↔ _;omega
def eq_ (x y:Term d):Query d:=.pure_ (.eq x y)
def iff_ (p q:Query d):Query d:=.or (.and p q) (.and (.not p) (.not q))
theorem iff_ok (F:CNF (Fin n)) (p q:Query d) (v:Fin d→ℕ):(iff_ p q).holds F v↔(p.holds F v↔q.holds F v):=by change (_∧_∨¬_∧¬_)↔_;tauto
theorem var_ (F:CNF (Fin n)) (p x:Term d) (v:Fin d→ℕ) (i:Fin (total F)) (pv:p.eval v=i.val):
    (Query.named false p x).holds F v ↔ ((table F).owner i).val=x.eval v:=by
  change PermissionExposedNamedEndpoint.AtName F (p.eval v) false (x.eval v)↔_;rw [pv];exact PermissionExposedBucketEndpoint.named .. 
theorem row_ (F:CNF (Fin n)) (p x:Term d) (v:Fin d→ℕ) (i:Fin (total F)) (pv:p.eval v=i.val):
    (Query.named true p x).holds F v ↔ n+((table F).row i).val=x.eval v:=by
  change PermissionExposedNamedEndpoint.AtName F (p.eval v) true (x.eval v)↔_;rw [pv];exact PermissionExposedBucketEndpoint.named ..
theorem sign_ (F:CNF (Fin n)) (p:Term d) (v:Fin d→ℕ) (i:Fin (total F)) (pv:p.eval v=i.val):
    (Query.sign p).holds F v ↔ (table F).sign i=true:=by
  change GlobalParitySourceSign.Positive F (p.eval v)↔_;rw [pv];exact GlobalParitySourceSign.signed ..
def lane (N p q:Term d):Query d:=
  .and (.ex N (.and (.named false p.up index) (.named false q.up index))) (iff_ (.sign p) (.sign q))
def sameRow (N M p q:Term d):Query d:=
  .ex M (.and (.named true p.up (N.up.plus index)) (.named true q.up (N.up.plus index)))
theorem lanes (F:CNF (Fin n)) (N p q:Term d) (v:Fin d→ℕ) (i j:Fin (total F))
    (nn:N.eval v=n) (pp:p.eval v=i.val) (qq:q.eval v=j.val):
    (lane N p q).holds F v ↔ (table F).lane i j:=by
  have named (t:Term d) (k:Fin (total F)) (tk:t.eval v=k.val) (x:ℕ):
      (Query.named false t.up index).holds F (extend v x)↔((table F).owner k).val=x:=by
    have z:=var_ F t.up index (extend v x) k ((Term.lifted ..).trans tk)
    simpa only [index_value] using z
  change (∃x<N.eval v,(_∧_)) ∧ (iff_ _ _).holds F v ↔ _
  rw [nn,iff_ok,sign_ F p v i pp,sign_ F q v j qq]
  simp only [named p i pp,named q j qq] 
  constructor
  · rintro ⟨⟨_,_,h,k⟩,s⟩;exact ⟨Fin.ext (h.trans k.symm),Bool.eq_iff_iff.mpr s⟩
  · rintro ⟨owners,signs⟩;exact ⟨⟨_,((table F).owner i).isLt,rfl,congrArg Fin.val owners.symm⟩,Bool.eq_iff_iff.mp signs⟩
theorem rows_ (F:CNF (Fin n)) (N M p q:Term d) (v:Fin d→ℕ) (i j:Fin (total F))
    (nn:N.eval v=n) (mm:M.eval v=F.length) (pp:p.eval v=i.val) (qq:q.eval v=j.val):
    (sameRow N M p q).holds F v ↔ (table F).row i=(table F).row j:=by
  have named (t:Term d) (k:Fin (total F)) (tk:t.eval v=k.val) (x:ℕ):
      (Query.named true t.up (N.up.plus index)).holds F (extend v x)↔((table F).row k).val=x:=by
    have z:=row_ F t.up (N.up.plus index) (extend v x) k ((Term.lifted ..).trans tk)
    change _↔n+_=N.up.eval _+index.eval _ at z
    simpa only [Term.lifted,index_value,nn,Nat.add_right_inj] using z
  change (∃x<M.eval v,_∧_)↔_
  simp only [mm,named p i pp,named q j qq]
  constructor
  · rintro ⟨_,_,u,t⟩;exact Fin.ext (u.trans t.symm)
  · intro eq;exact ⟨_,((table F).row i).isLt,rfl,congrArg Fin.val eq.symm⟩
def first_ (N H p:Term d):Query d:=.not (.ex H (.and (lt_ index p.up) (lane N.up p.up index)))
def last_ (N H p:Term d):Query d:=.not (.ex H (.and (lt_ p.up index) (lane N.up p.up index)))
def next_ (N H p q:Term d):Query d:=.and (lane N p q) (.and (lt_ p q)
  (.not (.ex H (.and (lt_ p.up index) (.and (lt_ index q.up) (lane N.up p.up index))))))
theorem lifted (F:CNF (Fin n)) (N p:Term d) (v:Fin d→ℕ) (i j:Fin (total F))
    (nn:N.eval v=n) (pp:p.eval v=i.val):
    (lane N.up p.up index).holds F (extend v j.val)↔(table F).lane i j:=
  lanes F _ _ _ _ i j ((Term.lifted ..).trans nn) ((Term.lifted ..).trans pp) (index_value ..)
theorem first_ok (F:CNF (Fin n)) (N H p:Term d) (v:Fin d→ℕ) (i:Fin (total F))
    (nn:N.eval v=n) (hh:H.eval v=total F) (pp:p.eval v=i.val):(first_ N H p).holds F v↔(table F).first_ i:=by
  change (¬∃r<H.eval v,(lt_ index p.up).holds F (extend v r) ∧ _)↔_;simp only [hh,lt_ok,index_value,Term.lifted,pp]
  constructor
  · intro no j h;by_contra! bad;exact no ⟨j.val,j.isLt,bad,(lifted F N p v i j nn pp).mpr h⟩
  · rintro yes ⟨r,hr,low,src⟩;let j:Fin (total F):=⟨r,hr⟩
    exact (not_lt_of_ge (yes j ((lifted F N p v i j nn pp).mp src))) low
theorem last_ok (F:CNF (Fin n)) (N H p:Term d) (v:Fin d→ℕ) (i:Fin (total F))
    (nn:N.eval v=n) (hh:H.eval v=total F) (pp:p.eval v=i.val):(last_ N H p).holds F v↔(table F).last_ i:=by
  change (¬∃r<H.eval v,(lt_ p.up index).holds F (extend v r) ∧ _)↔_;simp only [hh,lt_ok,index_value,Term.lifted,pp]
  constructor
  · intro no j h;by_contra! bad;exact no ⟨j.val,j.isLt,bad,(lifted F N p v i j nn pp).mpr h⟩
  · rintro yes ⟨r,hr,low,src⟩;let j:Fin (total F):=⟨r,hr⟩
    exact (not_lt_of_ge (yes j ((lifted F N p v i j nn pp).mp src))) low
theorem next_ok (F:CNF (Fin n)) (N H p q:Term d) (v:Fin d→ℕ) (i j:Fin (total F))
    (nn:N.eval v=n) (hh:H.eval v=total F) (pp:p.eval v=i.val) (qq:q.eval v=j.val):(next_ N H p q).holds F v↔(table F).next_ i j:=by
  change ( (lane N p q).holds F v ∧ (lt_ p q).holds F v ∧ ¬∃r<H.eval v,(lt_ p.up index).holds F (extend v r)∧(lt_ index q.up).holds F (extend v r)∧_)↔_
  simp only [lanes F N p q v i j nn pp qq,lt_ok,hh,index_value,Term.lifted,pp,qq]
  constructor
  · rintro ⟨x,y,no⟩;refine ⟨x,y,?_⟩;intro t hit lower;by_contra! bad;exact no ⟨t.val,t.isLt,lower,bad,(lifted F N p v i t nn pp).mpr hit⟩
  · rintro ⟨x,y,all_⟩;refine ⟨x,y,?_⟩;rintro ⟨r,hr,low,high,src⟩;let t:Fin (total F):=⟨r,hr⟩
    exact (not_lt_of_ge (all_ t ((lifted F N p v i t nn pp).mp src) low)) high
#print axioms next_ok
end Paper7.GlobalParitySourceLanes
