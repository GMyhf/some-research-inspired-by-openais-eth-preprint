import Paper7.AlgebraPermissionUniversalSignedClause
import Paper7.AlgebraPermissionUniversalMark
import Paper7.AlgebraPermissionUniversalWord

/-! Append two actual opposite ordinary singleton clauses on a fresh
variable. The identical literal-list instance has a zero Boolean root
and the exact nonzero signed marker factor in its nominal soft word. -/
namespace Paper7.PermissionUniversalMarkedCNF
open Finset DefinitionalCNF SourceFormula PermissionUniversalSoft PermissionUniversalClause
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V]

def marked (F:CNF V):CNF (V⊕Unit):=rename Sum.inl F++[[((.inr ()),false)],[((.inr ()),true)]]

omit [Fintype V] in
theorem terminal (F:CNF V) (z:V⊕Unit→Bool):¬Holds (marked F) z:=by
  intro h
  have a:=h [(Sum.inr (),false)] (List.mem_append_right _ (by simp))
  have b:=h [(Sum.inr (),true)] (List.mem_append_right _ (by simp))
  cases eq:z (.inr ()) <;> simp [clauseValue,literalValue,eq] at a b

def split:((V→Bool)×Bool)≃(V⊕Unit→Bool) where
  toFun x:=Sum.elim x.1 (fun _=>x.2)
  invFun z:=(fun v=>z (.inl v),z (.inr ()))
  left_inv _:=rfl
  right_inv z:=funext fun q=>by cases q <;> rfl

noncomputable def eval (F:CNF V) (z:V→Bool) (Q:Matrix Bool Bool ℤ):ℤ:=
  (F.map (fun C=>clause C z Q)).prod

theorem source_list (F:CNF V) (Q:Matrix Bool Bool ℤ):soft (formula F) Q=∑z:V→Bool,eval F z Q:=by
  rw [source];apply sum_congr rfl;intro z _
  rw [←List.prod_ofFn];exact congrArg List.prod (List.ofFn_getElem_eq_map F (fun C=>clause C z Q))

theorem one {X:Type} (v:X) (s:Bool) (z:X→Bool) (Q:Matrix Bool Bool ℤ):
    clause [(v,s)] z Q=Q (z v) s:=by
  cases s <;> simp [closed,weight]

omit [Fintype V] in
theorem per (F:CNF V) (z:V⊕Unit→Bool) (Q:Matrix Bool Bool ℤ):
    eval (marked F) z Q=eval F (z∘Sum.inl) Q*(Q (z (.inr ())) false*Q (z (.inr ())) true):=by
  simp [eval,marked,rename,List.map_map,Function.comp_def,relabel,one]

theorem factor (F:CNF V) (Q:Matrix Bool Bool ℤ):
    soft (formula (marked F)) Q=soft (formula F) Q*(Q.transpose*Q) false true:=by
  rw [source_list,source_list]
  let f (z:V⊕Unit→Bool):ℤ:=eval (marked F) z Q
  calc _=∑u:(V→Bool)×Bool,f (split u):=by
         convert (split.sum_comp f).symm using 1
         apply Finset.sum_congr _ (fun _ _=>rfl);ext;simp
       _=_:=by
         rw [Fintype.sum_prod_type,sum_mul]
         apply sum_congr rfl;intro z _
         simp only [f,per,split,Equiv.coe_fn_mk,Sum.elim_inr,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_bool]
         change eval F z Q *_+eval F z Q *_=eval F z Q*_
         ring

theorem given_word (F:CNF V) {p k r b:ℕ} (γ:SourceSeats.Word (k+2) r)
    (copies:CNFCloning.Position (marked F)×Bool↪SourceSeats.Copies b) (n:ℕ):
    PermissionUniversalWord.child (marked F) γ copies n p=
      (((2:ℤ)^PermissionUniversalWord.power (marked F) γ copies p*
        (soft (formula F) (edge (PermissionUniversalRight.coeff (k+2)))*
        soft PermissionUniversalMark.mark (edge (PermissionUniversalRight.coeff (k+2)))):ℤ):FinitePrecision.Word p):=by
  rw [PermissionUniversalWord.nominal,factor,PermissionUniversalMark.spin]

#print axioms terminal
#print axioms factor
#print axioms given_word
end Paper7.PermissionUniversalMarkedCNF
