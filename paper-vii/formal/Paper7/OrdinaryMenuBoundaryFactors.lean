import Paper7.OrdinaryMenuBoundaryGenuine
import Paper7.OrdinaryMenuSlotSpins

/-! Factor tables of the positive-only physical host. The original
variable copies retain both choices at degree zero. Each old clause
uses its own signed literal, and each appended clause has one positive
literal. The two half-wires of a subdividing vertex keep their equality
constraint. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical
open DefinitionalCNF CNFCloning CNFPortNetwork SourceSeats SourceHost SourceFormula NativeNetwork
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original
open LiteralFiles LiteralFiles.Layout
open scoped Classical BigOperators

def kind (n : Physical) : n.obj.N.V→Kind
  | .inl (.inl _) => .copy
  | .inl (.inr _) => .clause
  | .inr (_,b) => if b then .clause else .free
def all_ (n : Physical) (v : n.obj.N.V) (y : n.obj.N.E→Bool) (b : Bool) : Prop :=
  ∀e,n.obj.N.left e=v→y e=b
def matched (n : Physical) (v : n.obj.N.V) (y : n.obj.N.E→Bool) : Prop :=
  ∃e,n.obj.N.left e=v ∧ y e=Endpoints.bit n.p e
def scalar (n : Physical) (v : n.obj.N.V) (y : n.obj.N.E→Bool) : ℕ :=
  match n.kind v with
  | .copy => (if n.all_ v y false then 1 else 0)+(if n.all_ v y true then 1 else 0)
  | .clause => if n.matched v y then 1 else 0
  | .free => 1

theorem all_variable (n : Physical) (v : Fin n.p.n) (y : n.obj.N.E→Bool) (b : Bool) :
    n.all_ (.inl (.inl v)) y b ↔
      ∀e:PortPolynomial.Port (owner n.p.F) v,y (.inl (e.val,false))=b := by
  constructor
  · intro h e
    exact h _ (congrArg (fun x=>Sum.inl (Sum.inl x)) e.property)
  · rintro yes (⟨p,t⟩|e) same
    · cases t with
      | false => exact yes ⟨p,Sum.inl.inj (Sum.inl.inj same)⟩
      | true => exact False.elim (Sum.inr_ne_inl (Sum.inl.inj same))
    · exact False.elim (Sum.inr_ne_inl same)

theorem old_clause (n : Physical) (c : Fin n.p.F.length) (y : n.obj.N.E→Bool) :
    n.matched (.inl (.inr c)) y ↔
      ∃j:Fin n.p.F[c].length,y (.inl (⟨c,j⟩,true))=n.p.F[c][j].2 := by
  constructor
  · rintro ⟨(⟨⟨c',j⟩,b⟩|e),same,ok⟩
    · cases b with
      | false => exact False.elim (Sum.inl_ne_inr (Sum.inl.inj same))
      | true =>
        have eq_ : c'=c := Sum.inr.inj (Sum.inl.inj same)
        subst c'
        exact ⟨j,ok⟩
    · contradiction
  · rintro ⟨j,ok⟩
    exact ⟨.inl (⟨c,j⟩,true),rfl,ok⟩

theorem positive_clause (n : Physical) (v : _) (y : n.obj.N.E→Bool) :
    n.matched (.inr (v,true)) y ↔ y (.inr (v,true))=true := by
  constructor
  · rintro ⟨(e|e),same,ok⟩
    · contradiction
    · have eq_ : e=(v,true) := Sum.inr.inj same
      subst e
      exact ok
  · intro ok
    exact ⟨.inr (v,true),rfl,ok⟩

private theorem disjunction {m : ℕ} (xs ss : Fin m→Bool) :
    (List.ofFn (fun j=>if ss j then xs j else !(xs j))).any id=true ↔ ∃j,xs j=ss j := by
  simp only [List.any_eq_true,List.mem_ofFn,id_eq]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,ok⟩
    refine ⟨j,?_⟩
    cases hs:ss j <;>cases hx:xs j <;>simp_all
  · rintro ⟨j,ok⟩
    refine ⟨_,⟨j,rfl⟩,?_⟩
    rw [ok]
    cases ss j <;>rfl

private theorem castBit {A:Type} [Semiring A] (p:Prop) (d e:Decidable p):
    @ite A p d 1 0=((@ite ℕ p e 1 0:ℕ):A):=by
  by_cases h:p
  · simp only [if_pos h,Nat.cast_one]
  · simp only [if_neg h,Nat.cast_zero]

theorem left_value (n : Physical) (v : n.obj.N.V) (y : n.obj.N.E→Bool) :
    n.obj.N.lval v y=(n.scalar v y:Integral n.d.s n.d.ell) := by
  rcases v with (v|c)|⟨u,b⟩
  · change WireCopies.table (owner n.p.F) (fun _ _=>(1:Integral n.d.s n.d.ell)) v
      (fun e=>y (.inl (e.val,false)))=(((if n.all_ _ y false then 1 else 0)+
      (if n.all_ _ y true then 1 else 0):ℕ):_)
    rw [all_variable,all_variable]
    simp only [WireCopies.table,Fintype.sum_bool,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    ac_rfl
  · change (if (List.ofFn (fun i:Fin n.p.F[c].length=>if n.p.F[c][i].2 then
        y (.inl (⟨c,i⟩,true)) else !(y (.inl (⟨c,i⟩,true))))).any id then
        (1:Integral n.d.s n.d.ell) else 0)=
      ((if n.matched (.inl (.inr c)) y then 1 else 0:ℕ):Integral n.d.s n.d.ell)
    rw [old_clause,←disjunction]
    exact castBit (A:=Integral n.d.s n.d.ell) _ _ _
  · cases b with
    | false =>
      change (1:Integral n.d.s n.d.ell)=((1:ℕ):Integral n.d.s n.d.ell)
      exact Nat.cast_one.symm
    | true =>
      change (if y (.inr (u,true)) then (1:Integral n.d.s n.d.ell) else 0)=
        ((if n.matched (.inr (u,true)) y then 1 else 0:ℕ):Integral n.d.s n.d.ell)
      rw [positive_clause]
      exact castBit (A:=Integral n.d.s n.d.ell) _ _ _

def mate (n : Physical) : n.obj.N.W→Bool→n.obj.N.E
  | .inl e,b => .inl (e,b)
  | .inr u,b => .inr (u,b)
theorem right_here (n : Physical) (v : n.obj.N.W) (b : Bool) : n.obj.N.right (n.mate v b)=v := by
  cases v <;>rfl
theorem right_all (n : Physical) (v : n.obj.N.W) (y : n.obj.N.E→Bool) (b : Bool) :
    (∀e,n.obj.N.right e=v→y e=b) ↔ y (n.mate v false)=b ∧ y (n.mate v true)=b := by
  constructor
  · intro ok
    exact ⟨ok _ (right_here n v false),ok _ (right_here n v true)⟩
  · rintro ⟨a,c⟩ e eq_
    have here : ∃s,e=n.mate (n.obj.N.right e) s := by
      rcases e with ⟨p,t⟩|⟨p,t⟩ <;>exact ⟨t,rfl⟩
    obtain ⟨s,proof⟩:=here
    rw [eq_] at proof
    rw [proof]
    cases s <;>assumption
theorem right_value (n : Physical) (v : n.obj.N.W) (y : n.obj.N.E→Bool) :
    n.obj.N.rval v y=if y (n.mate v false)=y (n.mate v true) then (1:Integral n.d.s n.d.ell) else 0 := by
  cases v <;>rfl

end Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.left_value
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.right_value
