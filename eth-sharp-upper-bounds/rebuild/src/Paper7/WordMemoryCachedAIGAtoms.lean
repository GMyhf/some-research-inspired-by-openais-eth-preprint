import Paper7.WordMemoryCachedAIGView

/-! The concrete comparator starts with the standard false declaration
and the public input atoms in reverse allocation order. All of these
uncached declarations preserve the actually empty gate cache. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat
variable {α : Type} [DecidableEq α] [Hashable α]

theorem atoms (n : ℕ) (names : Fin n→α):
    (declareAtoms n names).graph.decls.toList=.false::(List.ofFn names).reverse.map AIG.Decl.atom ∧
      (∀j,pin ((declareAtoms n names).port j)=(n-j.val,false)) ∧
      ∀d:AIG.Decl α,((declareAtoms n names).graph.cache.val)[d]?=none:=by
  induction n with
  | zero=>refine ⟨rfl,fun j=>Fin.elim0 j,?_⟩;intro d;simp [declareAtoms,AIG.empty,AIG.Cache.empty]
  | succ n ih=>
    let tail:=declareAtoms n (fun j=>names j.succ)
    obtain ⟨nodes,ps,empty_⟩:=ih (fun j=>names j.succ)
    change tail.graph.decls.toList=_ at nodes
    constructor
    · change (tail.graph.decls.push _).toList=_
      rw [Array.toList_push,nodes,List.ofFn_succ,List.reverse_cons,List.map_append];rfl
    constructor
    · intro j;refine Fin.cases ?_ (fun i=>?_) j
      · change (tail.graph.decls.size,false)=_
        rw [declareAtoms_size];rfl
      · have old:=ps i;change pin (tail.port i)=(n-i.val,false) at old
        change pin (tail.port i)=_;rw [old];change (n-i.val,false)=(n+1-(i.val+1),false);congr 1;omega
    · intro d;change (tail.graph.cache.noUpdate (decl:=.atom (names 0))).val[d]?=none
      unfold AIG.Cache.noUpdate;exact empty_ d

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.atoms
