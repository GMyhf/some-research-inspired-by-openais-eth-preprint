import Paper7.MainUniformFormulaSemantics

/-! A width-k clause is evaluated by its deterministic row of binary OR
gates. A single false auxiliary supplies absent fields, empty clauses and
the left input of each first gate. -/
noncomputable section
namespace Paper7.MainUniform.ClausePrefix
open CloneIncidence MarkedIncidence NativeDfsControl NativeDfsControl.Files Numbers Labels
open scoped BigOperators
structure Raw where
  n : ℕ
  c : ℕ
  k : ℕ
  m : ℕ
  kpos : 0<k
  literal : Fin c→Fin k→Option (Fin n×Bool)
  pin : Fin n→Bool→Option (Fin m)
namespace Raw
abbrev Slot (p:Raw):=Fin p.c×Fin p.k
def A (p:Raw):ℕ:=p.c*p.k
def U (p:Raw):ℕ:=p.n+(1+p.A)
def S (p:Raw):ℕ:=p.A*4+(p.c+1)
def P (p:Raw):ℕ:=p.S*3
def slot (p:Raw):p.Slot≃Fin p.A:=finProdFinEquiv
abbrev Name (p:Raw):=Fin p.n⊕(Fin 1⊕p.Slot)
abbrev Row (p:Raw):=(p.Slot×(Bool×Bool))⊕(Fin p.c⊕Fin 1)
def name (p:Raw):p.Name≃Fin p.U:=(Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) p.slot).trans finSumFinEquiv)).trans finSumFinEquiv
def pairCode:Bool×Bool≃Fin 4:=(Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv
def row (p:Raw):p.Row≃Fin p.S:=(Equiv.sumCongr ((Equiv.prodCongr p.slot pairCode).trans finProdFinEquiv) finSumFinEquiv).trans finSumFinEquiv
def primary (p:Raw) (v:Fin p.n):Fin p.U:=p.name (.inl v)
def zero (p:Raw):Fin p.U:=p.name (.inr (.inl 0))
def gate (p:Raw) (s:p.Slot):Fin p.U:=p.name (.inr (.inr s))
def prevSlot (p:Raw) (s:p.Slot):p.Slot:=(s.1,⟨s.2.val-1,(Nat.sub_le ..).trans_lt s.2.isLt⟩)
def prev (p:Raw) (s:p.Slot):Fin p.U:=if s.2.val=0 then p.zero else p.gate (p.prevSlot s)
def last (p:Raw) (f:Fin p.c):p.Slot:=(f,⟨p.k-1,by have h:=p.kpos;omega⟩)
def item (p:Raw) (s:p.Slot):Option (Fin p.n×Bool):=p.literal s.1 s.2
def atom (p:Raw) (s:p.Slot):Fin p.U×Bool:=(p.item s).elim (p.zero,true) (fun l=>(p.primary l.1,l.2))
def test {A:Type} (a:A×Bool) (wanted:Bool):A×Bool:=(a.1,if a.2 then wanted else !wanted)
def literals (p:Raw):p.Row→Fin 3→Fin p.U×Bool
  | .inl (s,a,b)=>![(p.prev s,!a),test (p.atom s) (!b),(p.gate s,a||b)]
  | .inr (.inl f)=>fun _=>(p.gate (p.last f),true)
  | .inr (.inr _)=>fun _=>(p.zero,false)
def address (p:Raw) (i:Fin p.P):Fin p.S×Fin 3:=finProdFinEquiv.symm i
def field_ (p:Raw) (i:Fin p.P):Fin p.U×Bool:=let a:=p.address i;p.literals (p.row.symm a.1) a.2
def mark (p:Raw) (u:Fin p.U) (b:Bool):Option (Fin p.m):=(p.name.symm u).elim (fun v=>p.pin v b) (fun _=>none)
def plain (p:Raw):Plain where
  V:=p.U
  F:=p.S
  I:=p.P
  m:=p.m
  var:=fun j=>(p.field_ j).1
  fac:=fun j=>(p.address j).1
  sign:=fun j=>(p.field_ j).2
  pin:=p.mark
  width f:=by
    let get:=fun a:{i:Fin p.P//(p.address i).1=f}=>(p.address a.val).2
    have inj:Function.Injective get:=by
      intro a b h;apply Subtype.ext;apply finProdFinEquiv.symm.injective;exact Prod.ext (a.property.trans b.property.symm) h
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective get inj

def truth (p:Raw) (x:Fin p.n→Bool) (s:p.Slot):Bool:=(p.item s).elim false (fun l=>x l.1==l.2)
def accum (p:Raw) (x:Fin p.n→Bool) (f:Fin p.c):ℕ→Bool
  | 0=>false
  | j+1=>p.accum x f j || (if h:j<p.k then p.truth x (f,⟨j,h⟩) else false)
def accepts (p:Raw) (x:Fin p.n→Bool):Prop:=∀f:Fin p.c,p.accum x f p.k=true
instance (p:Raw) (x:Fin p.n→Bool):Decidable (p.accepts x):=Fintype.decidableForallFintype
def extend_ (p:Raw) (x:Fin p.n→Bool) (u:Fin p.U):Bool:=(p.name.symm u).elim x (Sum.elim (fun _=>false) (fun s=>p.accum x s.1 (s.2.val+1)))
def project (p:Raw) (y:Fin p.U→Bool) (j:Fin p.n):Bool:=y (p.primary j)
def read_ (p:Raw) (y:Fin p.U→Bool) (s:p.Slot):Bool:=y (p.atom s).1==(p.atom s).2
def consistent (p:Raw) (y:Fin p.U→Bool):Prop:=
  (∀s:p.Slot,y (p.gate s)=(y (p.prev s)||p.read_ y s)) ∧ (∀f:Fin p.c,y (p.gate (p.last f))=true) ∧ y p.zero=false

theorem at_row (p:Raw) (y:Fin p.U→Bool) (r:p.Row):
    (∃i:Fin p.P,p.plain.fac i=p.row r ∧ y (p.plain.var i)=p.plain.sign i)↔∃j:Fin 3,y (p.literals r j).1=(p.literals r j).2:=by
  constructor
  · rintro ⟨i,eq_,hit⟩;refine ⟨(p.address i).2,?_⟩;change (p.address i).1=p.row r at eq_
    change y (p.literals (p.row.symm (p.address i).1) _).1=(p.literals _ _).2 at hit
    simpa only [eq_,Equiv.symm_apply_apply] using hit
  · rintro ⟨j,h⟩;let i:Fin p.P:=finProdFinEquiv (p.row r,j)
    have a:p.address i=(p.row r,j):=finProdFinEquiv.symm_apply_apply _
    refine ⟨i,congrArg Prod.fst a,?_⟩
    change y (p.literals (p.row.symm (p.address i).1) (p.address i).2).1=(p.literals _ _).2
    simpa only [a,Equiv.symm_apply_apply] using h

theorem gate_prop (p:Raw) (y:Fin p.U→Bool) (s:p.Slot) (a b:Bool):
    (∃j:Fin 3,y (p.literals (.inl (s,a,b)) j).1=(p.literals (.inl (s,a,b)) j).2)↔
      (y (p.prev s)=a→p.read_ y s=b→y (p.gate s)=(a||b)):=by
  rw [Fin.exists_fin_succ,Fin.exists_fin_succ,Fin.exists_fin_succ]
  simp only [Fin.exists_fin_zero,or_false]
  change (y (p.prev s)=(!a) ∨ y (p.atom s).1=(if (p.atom s).2 then !b else !!b) ∨ y (p.gate s)=(a||b))↔_
  unfold read_;cases y (p.prev s) <;>cases y (p.gate s) <;>cases y (p.atom s).1 <;>cases (p.atom s).2 <;>cases a <;>cases b <;>decide
theorem constraints (p:Raw) (y:Fin p.U→Bool):Satisfies p.plain.var p.plain.fac p.plain.sign y ↔p.consistent y:=by
  have data_ (f:Fin p.c):(∃j:Fin 3,y (p.literals (.inr (.inl f)) j).1=(p.literals (.inr (.inl f)) j).2)↔y (p.gate (p.last f))=true:=
    ⟨fun ⟨_,h⟩=>h,fun h=>⟨0,h⟩⟩
  have z (v:Fin 1):(∃j:Fin 3,y (p.literals (.inr (.inr v)) j).1=(p.literals (.inr (.inr v)) j).2)↔y p.zero=false:=
    ⟨fun ⟨_,h⟩=>h,fun h=>⟨0,h⟩⟩
  constructor
  · intro h;refine ⟨fun s=>?_,fun f=>(data_ f).mp ((p.at_row y _).mp (h _)),(z 0).mp ((p.at_row y _).mp (h _))⟩
    exact (p.gate_prop y s _ _).mp ((p.at_row y _).mp (h _)) rfl rfl
  · rintro ⟨eq_,done_,zero_⟩ f;obtain ⟨r,rfl⟩:=p.row.surjective f;apply (p.at_row y r).mpr
    rcases r with ⟨s,a,b⟩|f|u
    · apply (p.gate_prop y s a b).mpr;rintro rfl rfl;exact eq_ s
    · exact (data_ f).mpr (done_ f)
    · exact (z u).mpr zero_
end Raw
end Paper7.MainUniform.ClausePrefix
#print axioms Paper7.MainUniform.ClausePrefix.Raw.constraints
