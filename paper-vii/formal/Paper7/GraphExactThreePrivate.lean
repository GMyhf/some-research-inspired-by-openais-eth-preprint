import Paper7.GraphExactThreeClean
import Mathlib.Tactic.FinCases

/-! Seven explicit clauses on distinct private variables exclude the seven
nonzero three-bit valuations. A short row takes just the required positive
private literals. -/
namespace Paper7.GraphExactThree
open DefinitionalCNF CNFCloning

def triple (a b c : Bool) : Clause (Fin 3) := [(0,a),(1,b),(2,c)]

def force : CNF (Fin 3) :=
  [triple false false false,triple false false true,triple false true false,
   triple false true true,triple true false false,triple true false true,triple true true false]

theorem force_value (x : Fin 3→Bool) : Holds force x ↔ ∀i,x i=false := by
  change (∀c∈force,clauseValue x c=true) ↔ _ 
  rw [←List.all_eq_true]
  have test : ∀ p : Fin 3→Bool,force.all (clauseValue p)=true ↔ ∀i,p i=false := by decide
  exact test x

theorem force_shape : force.length=7 ∧ (∀c∈force,c.length=3 ∧ (c.map Prod.fst).Nodup) ∧
    ∀i,occurrences force i=7 := by decide

variable {V : Type} (F : CNF V)

abbrev Short := {i : Fin F.length // F[i].length<3}
abbrev Name := V⊕(Short F×Fin 3)

def owner (i : Short F) (j : Fin 3) : Name F := .inr (i,j)

def prefix_ (i : Fin F.length) : Clause (Name F) := F[i].map (fun l => (Sum.inl l.1,l.2))

def filler (i : Short F) : Clause (Name F) :=
  ((List.finRange 3).take (3-F[i.val].length)).map (fun j => (owner F i j,true))

def block (i : Fin F.length) : CNF (Name F) :=
  if h : F[i].length<3 then
    let s : Short F := ⟨i,h⟩
    rename (owner F s) force++[prefix_ F i++filler F s]
  else [prefix_ F i]

def expanded : CNF (Name F) := (List.finRange F.length).flatMap (block F)

theorem prefix_value (i : Fin F.length) (y : Name F→Bool) :
    clauseValue y (prefix_ F i)=clauseValue (y∘Sum.inl) F[i] := by
  simp only [prefix_,clauseValue,List.any_map]
  rfl

theorem filler_false (i : Short F) (y : Name F→Bool) (z : ∀j,y (owner F i j)=false) :
    clauseValue y (filler F i)=false := by
  rw [clauseValue,filler,List.any_map]
  apply List.any_eq_false.mpr
  intro j _
  simp [literalValue,z]

theorem block_short (i : Short F) (y : Name F→Bool) :
    Holds (block F i.1) y ↔ (∀j,y (owner F i j)=false) ∧ clauseValue (y∘Sum.inl) F[i.1]=true := by
  rw [block,dif_pos i.2,holds_append,holds_rename,force_value]
  change ((∀j,y (owner F i j)=false) ∧ Holds [prefix_ F i.1++filler F i] y) ↔ _
  apply and_congr_right
  intro h
  simp only [Holds,List.mem_singleton,forall_eq]
  change ((prefix_ F i.1++filler F i).any _ = true) ↔ _
  rw [List.any_append]
  change ((clauseValue y (prefix_ F i.1) || clauseValue y (filler F i)) = true) ↔ _
  rw [filler_false _ _ _ h,Bool.or_false,prefix_value]

theorem expanded_models (y : Name F→Bool) :
    Holds (expanded F) y ↔ Holds F (y∘Sum.inl) ∧ ∀s j,y (owner F s j)=false := by
  have all : Holds (expanded F) y ↔ ∀i,Holds (block F i) y := by
    constructor
    · intro h i c hc;exact h c (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hc⟩)
    · intro h c hc;obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hc;exact h i c hi
  rw [all]
  constructor
  · intro h
    constructor
    · intro c hc
      obtain ⟨i,hi⟩:=List.mem_iff_get.mp hc
      subst c
      by_cases short : F[i].length<3
      · exact ((block_short F ⟨i,short⟩ y).mp (h i)).2
      · have e := h i
        rw [block,dif_neg short] at e
        exact (prefix_value F i y) ▸ e _ (by simp)
    · intro s
      exact ((block_short F s y).mp (h s.1)).1
  · rintro ⟨old,private_⟩ i
    by_cases s : F[i].length<3
    · exact (block_short F ⟨i,s⟩ y).mpr ⟨private_ _,old _ (List.getElem_mem ..)⟩
    · rw [block,dif_neg s]
      intro c hc
      rw [List.mem_singleton.mp hc,prefix_value]
      exact old _ (List.getElem_mem ..)

def models : {y : Name F→Bool // Holds (expanded F) y}≃{x : V→Bool // Holds F x} where
  toFun y := ⟨y.1∘Sum.inl,((expanded_models F y.1).mp y.2).1⟩
  invFun x := ⟨Sum.elim x.1 (fun _ => false),(expanded_models F _).mpr ⟨x.2,fun _ _ => rfl⟩⟩
  left_inv y := by
    apply Subtype.ext;funext i
    cases i with
    | inl => rfl
    | inr t => exact (((expanded_models F y.1).mp y.2).2 t.1 t.2).symm
  right_inv _ := rfl

end Paper7.GraphExactThree
#print axioms Paper7.GraphExactThree.force_value
#print axioms Paper7.GraphExactThree.expanded_models
#print axioms Paper7.GraphExactThree.models
