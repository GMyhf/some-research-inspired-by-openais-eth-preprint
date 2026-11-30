import Paper7.OrdinaryMenuThresholdDecision
import Paper7.AlgebraPhysicalCells
import Paper7.AlgebraActiveCells
import Paper7.AlgebraCellOwnership

/-! Literal extension by one fixed unit on every fresh variable. Its
physical occurrence count, preservation of all old clauses and projection
of direct MAIN collision loads use exactly this one input formula. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open DefinitionalCNF OrdinaryPermissions CNFCloning OrdinaryMenuThreshold SourceUnions HeavyWords
open scoped Classical BigOperators
variable {X:Type} {k:ℕ}
def unitRows (sign:Fin k→Bool):CNF (Fin k):=List.ofFn (fun i=>[(i,sign i)])
def host (F:CNF X) (sign:Fin k→Bool):CNF (X⊕Fin k):=joined F (unitRows sign)
theorem units (sign:Fin k→Bool) (x:Fin k→Bool):Holds (unitRows sign) x ↔ x=sign:=by
  constructor
  · intro h;funext i;have at_:=h [(i,sign i)] (List.mem_ofFn.mpr ⟨i,rfl⟩)
    cases h₁:x i <;>cases h₂:sign i <;>simp_all [clauseValue,literalValue]
  · rintro rfl c hc;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc
    cases h:x j <;>simp [clauseValue,literalValue,h]
theorem value (F:CNF X) (sign:Fin k→Bool):Nat.card (Model (host F sign))=Nat.card (Model F):=by
  have e:Model (unitRows sign)≃Unit:=
    ⟨fun _=>(),fun _=>⟨sign,(units sign sign).mpr rfl⟩,fun x=>Subtype.ext ((units sign x.val).mp x.property).symm,fun _=>rfl⟩
  rw [host,Nat.card_congr (product F (unitRows sign)),Nat.card_prod,Nat.card_congr e]
  simp
theorem literal_count (F:CNF X) (sign:Fin k→Bool):lengthSum (host F sign)=lengthSum F+k:=by
  simp [host,joined,rename,unitRows,lengthSum,List.map_ofFn,Function.comp_def]
theorem rows (F:CNF X) (sign:Fin k→Bool):(host F sign).length=F.length+k:=by
  simp [host,joined,rename,unitRows]
def clause (F:CNF X) (sign:Fin k→Bool) (i:Fin F.length):Fin (host F sign).length:=
  ⟨i.val,by rw [rows];omega⟩
theorem original_clause (F:CNF X) (sign:Fin k→Bool) (i:Fin F.length):
    (host F sign)[clause F sign i]=(F[i]).map (fun l=>(Sum.inl l.1,l.2)):=by
  have h:i.val<(rename (Sum.inl (β:=Fin k)) F).length:=by simpa only [rename,List.length_map] using i.isLt
  have h':i.val<(rename (Sum.inl (β:=Fin k)) F ++ rename (Sum.inr (α:=X)) (unitRows sign)).length:=by
    rw [List.length_append];omega
  change (rename (Sum.inl (β:=Fin k)) F ++ rename (Sum.inr (α:=X)) (unitRows sign))[i.val]'h'=_
  rw [List.getElem_append_left h]
  simp only [rename,List.getElem_map]
  rfl
def occurrence (F:CNF X) (sign:Fin k→Bool):Position F↪Position (host F sign) where
  toFun p:=⟨clause F sign p.1,⟨p.2.val,by rw [original_clause,List.length_map];exact p.2.isLt⟩⟩
  inj':=by
    rintro ⟨i,j⟩ ⟨l,b⟩ eq_
    have e:i=l:=Fin.ext (congrArg (fun z:Position (host F sign)=>z.1.val) eq_)
    subst l
    have q:j=b:=Fin.ext (congrArg (fun z:Position (host F sign)=>z.2.val) eq_)
    subst b;rfl
variable {A:Type} [Fintype A] [DecidableEq A] [Nonempty A] {u:ℕ}
variable (F:CNF X) (sign:Fin k→Bool)
  (l:Fin (host F sign).length→Word u A) (c:X⊕Fin k→Word u A)
def main (p:Position (host F sign)):= (l p.1,c (owner (host F sign) p))
variable {Z:Type} [Fintype Z] (pin:Z↪Position F)
def oldOwner(z:Z):Word u A:=l (clause F sign (pin z).1)
theorem main_density (printed:∀x y,(Fintype.card A^(u+1))^2*size (main F sign l c) (x,y)≤2*lengthSum (host F sign)) (x:Word u A):
    Fintype.card A^(u+1)*size (oldOwner F sign l pin) x≤2*(lengthSum F+k):=by
  have one:=CellOwnership.marginal (pin.trans (occurrence F sign)) (main F sign l c) (oldOwner F sign l pin)
    (fun _=>rfl) (lengthSum (host F sign)) (fun x y=>by simpa only [Word,Fintype.card_fun,Fintype.card_fin] using printed x y) x
  simpa only [Word,Fintype.card_fun,Fintype.card_fin,literal_count] using one
end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.value
#print axioms Paper7.OrdinaryMenuCore.Padded.main_density
