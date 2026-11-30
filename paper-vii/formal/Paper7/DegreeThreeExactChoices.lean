import Paper7.DegreeThreeExactTable
import Mathlib.Data.Fintype.Prod

/-! Exact-one models choose a unique true position in every triple,
including triples with repeated variable addresses. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.ExactTable
open scoped BigOperators
variable {n m:ℕ}

theorem three_choices:∀v:Fin 3→Bool,
    (∑j:Fin 3,(v j).toNat)=1 ↔ ∃!j:Fin 3,∀k,v k=true↔j=k:=by
  unfold ExistsUnique
  decide

open scoped Classical

def Compatible (T:ExactTable n m) (x:Fin n→Bool) (choice:Fin m→Fin 3):Prop:=
  ∀c j,x (T.owner c j)=true↔choice c=j
abbrev Choices (T:ExactTable n m):={z:(Fin n→Bool)×(Fin m→Fin 3)//T.Compatible z.1 z.2}

theorem compatible_holds (T:ExactTable n m) {x:Fin n→Bool} {choice:Fin m→Fin 3}
    (h:T.Compatible x choice):T.Holds x:=by
  intro c
  apply (three_choices (fun j=>x (T.owner c j))).mpr
  refine ⟨choice c,h c,?_⟩
  intro j hj
  exact ((h c j).mp ((hj j).mpr rfl)).symm

def forgetChoices (T:ExactTable n m) (z:T.Choices):T.Models:=
  ⟨z.val.1,T.compatible_holds z.property⟩

theorem forget_injective (T:ExactTable n m):Function.Injective T.forgetChoices:=by
  rintro ⟨⟨x,p⟩,hp⟩ ⟨⟨y,q⟩,hq⟩ eq
  have xy:x=y:=congrArg Subtype.val eq
  subst y
  apply Subtype.ext
  change (x,p)=(x,q)
  apply Prod.ext
  · rfl
  funext c
  exact (hp c (q c)).mp ((hq c (q c)).mpr rfl)

theorem forget_surjective (T:ExactTable n m):Function.Surjective T.forgetChoices:=by
  rintro ⟨x,hx⟩
  have exists_ (c:Fin m):∃j:Fin 3,∀k,x (T.owner c k)=true↔j=k:=
    ((three_choices _).mp (hx c)).exists
  let p:=fun c=>Classical.choose (exists_ c)
  refine ⟨⟨(x,p),fun c=>Classical.choose_spec (exists_ c)⟩,rfl⟩

def choicesEquiv (T:ExactTable n m):T.Models≃T.Choices:=
  (Equiv.ofBijective T.forgetChoices ⟨T.forget_injective,T.forget_surjective⟩).symm

end Paper7.DegreeThreeHamiltonian.ExactTable
#print axioms Paper7.DegreeThreeHamiltonian.ExactTable.choicesEquiv
