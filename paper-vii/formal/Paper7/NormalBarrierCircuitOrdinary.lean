import Paper7.CNFPortNetwork
import Paper7.TruthPins
import Paper7.NormalBarrierSourceWindow

/-! An ordinary graph for a public CNF and additional privately
signed unary clauses. Its real wire and row types are fixed before
the signs. All equations are literal occurrence tensors. -/

noncomputable section
namespace Paper7.NormalBarrier.CircuitOrdinary
open DefinitionalCNF CNFCloning NativeNetwork ExposedOrdinary SourceHost
open scoped BigOperators Classical
variable {A I R:Type} [Fintype A] [Fintype I] [CommRing R] (F:CNF A) (p:I→A)

abbrev Edge := Position F ⊕ I
abbrev Site := A ⊕ (Fin F.length ⊕ I)
def varEnd : Edge (I:=I) F→A := Sum.elim (owner F) p
def clauseEnd : Edge (I:=I) F→Fin F.length⊕I := Sum.elim (fun q=>Sum.inl q.1) Sum.inr

def incidence (e:Edge (I:=I) F×Bool) : Site (I:=I) F :=
  if e.2 then .inr (clauseEnd F e.1) else .inl (varEnd F p e.1)

def tensors (z:I→Bool) : OrdinaryMenu.Tensors (incidence F p) R
  | .inl a,X => WireCopies.table (varEnd F p) (fun _ _=>(1:R)) a
      (fun e=>X ⟨(e.val,false),congrArg Sum.inl e.property⟩)
  | .inr (.inl j),X => CNFPortNetwork.clauseTable F j
      (fun e=>X ⟨(Sum.inl e.val,true),congrArg Sum.inr (congrArg Sum.inl e.property)⟩)
  | .inr (.inr i),X => if X ⟨(Sum.inr i,true),rfl⟩=z i then 1 else 0

def keep (z:I→Bool) (a:A→Bool) := Holds F a ∧ ∀i,a (p i)=z i

theorem contracted (z:I→Bool) :
    contraction (subdivide (incidence F p) (tensors (R:=R) F p z))=(Nat.card {a:A→Bool // keep F p z a}:R) := by
  classical
  let T:=tensors (R:=R) F p z
  have base:=ExposedOrdinary.original (incidence F p) T (fun _:Empty=>false)
  rw [network,disjoint_value,MarkerHost.signed_value,mul_one] at base
  rw [base]
  let B (x:Edge (I:=I) F→Bool) : R := (∏j,CNFPortNetwork.clauseTable F j (fun e=>x (Sum.inl e.val)))*
    ∏i,if x (Sum.inr i)=z i then 1 else 0
  have split (x:Edge (I:=I) F→Bool) : (∏v,T v (fun q=>x q.val.1))=
      (∏v,WireCopies.table (varEnd F p) (fun _ _=>(1:R)) v (fun q=>x q.val))*B x := by
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]; rfl
  have fixed (a:A→Bool) : B (fun e=>a (varEnd F p e))=if keep F p z a then 1 else 0 := by
    simp only [B,varEnd,Sum.elim_inl,Sum.elim_inr,CNFPortNetwork.clause_product]
    by_cases h:∀i,a (p i)=z i
    · simp [keep,h]
    · obtain ⟨i,bad⟩:=not_forall.mp h
      have zero : (∏j,if a (p j)=z j then (1:R) else 0)=0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (if_neg bad)
      simp [keep,h,zero]
  simp only [split]
  rw [WireCopies.contraction (varEnd F p) (fun _ _=>(1:R)) B]
  simp only [Finset.prod_const_one,one_mul,fixed,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

omit [Fintype A] in
theorem one_private_sign (z z':I→Bool) (i:I) (agree:∀j,j≠i→z j=z' j) (v:Site (I:=I) F)
    (other:v≠Sum.inr (Sum.inr i)) : tensors (R:=R) F p z v=tensors F p z' v := by
  rcases v with v|j|j
  · rfl
  · rfl
  · have ne:j≠i:=by simpa using other
    funext X; dsimp only [tensors]; rw [agree j ne]

end Paper7.NormalBarrier.CircuitOrdinary

#print axioms Paper7.NormalBarrier.CircuitOrdinary.contracted
#print axioms Paper7.NormalBarrier.CircuitOrdinary.one_private_sign
