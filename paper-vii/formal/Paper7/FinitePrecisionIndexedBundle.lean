import Paper7.FinitePrecisionIndexedInlining

namespace Paper7.IndexedInlining
open SharedCircuit TruthComposition
variable {I:Type} {n m:ℕ}

private def remapPush (a:Appended I n m) (g:TruthCNF.Gate I m) : Appended I n (m+1):=
  ⟨a.length+1,.push a.body (remap a.fresh g),fun i=>(a.old i).succ,Fin.cases 0 (fun i=>(a.fresh i).succ)⟩

theorem appended (p:Program (TruthCNF.Gate I) n) (q:Program (TruthCNF.Gate I) m) :
    asApp (copy p Sum.inl q)=append p q := by
  induction q with
  | empty=>
    change Appended.mk _ p _ _=Appended.mk _ p _ _
    congr
    funext i;exact i.elim0
  | @push m q g ih=>
    change _=remapPush (append p q) g
    rw [←ih]
    have h:TruthInlining.gate (n:=n) Sum.inl (old n m) (fresh n m) g=remap (fresh n m) g:=by cases g <;> rfl
    change Appended.mk _ (.push _ _) _ _=Appended.mk _ (.push _ _) _ _
    rw [h];congr
    funext i;refine Fin.cases ?_ (fun a=>?_) i <;> rfl

structure Panel (I:Type) (k:ℕ) where
  value : TruthInlining.Bundle I k
  visits : ℕ
  links : ℕ

def panel : (k:ℕ)→(Fin k→Circuit I)→Panel I k
  | 0,_=>⟨⟨0,.empty,Fin.elim0⟩,0,0⟩
  | k+1,f=>
    let t:=panel k (fun j=>f j.succ)
    let r:=copy t.value.body Sum.inl (f 0).body
    let a:=asApp r
    ⟨⟨a.length,a.body,Fin.cases (a.fresh (f 0).output) (fun j=>a.old (t.value.outputs j))⟩,
      t.visits+r.visits,t.links+r.links⟩

private def consVal (t:TruthInlining.Bundle I m) (u:Circuit I) : TruthInlining.Bundle I (m+1):=
  let a:=append t.body u.body
  ⟨a.length,a.body,Fin.cases (a.fresh u.output) (fun j=>a.old (t.outputs j))⟩

theorem panel_value (k:ℕ) (f:Fin k→Circuit I) : (panel k f).value=TruthInlining.bundle k f := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change _=consVal (TruthInlining.bundle k (fun j=>f j.succ)) (f 0)
    rw [←ih]
    let t:=panel k (fun j=>f j.succ)
    let view (a:Appended I t.value.length (f 0).length) : TruthInlining.Bundle I (k+1):=
      ⟨a.length,a.body,Fin.cases (a.fresh (f 0).output) (fun j=>a.old (t.value.outputs j))⟩
    exact congrArg view (appended t.value.body (f 0).body)

theorem panel_work (k:ℕ) (f:Fin k→Circuit I) :
    (panel k f).visits=(∑i,(f i).length) ∧ (panel k f).links≤2*∑i,(f i).length := by
  induction k with
  | zero=>simp [panel]
  | succ k ih=>
    let t:=panel k (fun j=>f j.succ)
    obtain ⟨a,b⟩:=ih (fun j=>f j.succ)
    obtain ⟨c,d⟩:=work t.value.body (Sum.inl : I→_) (f 0).body
    change t.visits+(copy t.value.body Sum.inl (f 0).body).visits=_ ∧
      t.links+(copy t.value.body Sum.inl (f 0).body).links≤_
    rw [Fin.sum_univ_succ];change t.visits=_ at a;change t.links≤_ at b;omega

#print axioms panel_value
#print axioms panel_work
end Paper7.IndexedInlining
