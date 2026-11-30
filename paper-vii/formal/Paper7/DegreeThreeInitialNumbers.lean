import Paper7.DegreeThreeBaseWired
import Paper7.DegreeThreePhysicalRepresent

/-! Fixed consecutive numeric names for all base vertices, named edges
and public signals. These are the actual physical file addresses. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Initial
open Equiv
open scoped Classical

def M (n m:ℕ):=Base.N n m+(n+m*6)
def L (n m:ℕ):=n+m*3
def extraIds (n m:ℕ):Base.Extra n m≃Fin (n+m*6):=
  ((Equiv.refl (Fin n)).sumCongr finProdFinEquiv).trans finSumFinEquiv
def edgeIds (n m:ℕ):Base.Edge n m≃Fin (M n m):=
  ((Base.ids n m).sumCongr (extraIds n m)).trans finSumFinEquiv
def labelIds (n m:ℕ):Base.Label n m≃Fin (L n m):=
  ((Equiv.refl (Fin n)).sumCongr finProdFinEquiv).trans finSumFinEquiv

variable {n m:ℕ}
theorem main_address (v:Base.Vertex n m):(edgeIds n m (.inl v)).val=(Base.ids n m v).val:=rfl
theorem variable_address (v:Fin n):(edgeIds n m (.inr (.inl v))).val=Base.N n m+v.val:=rfl
theorem clause_address (c:Fin m) (i:Fin 6):
    (edgeIds n m (.inr (.inr (c,i)))).val=Base.N n m+(n+(i.val+6*c.val)):=rfl
theorem variable_label (v:Fin n):(labelIds n m (.inl v)).val=v.val:=rfl
theorem clause_label (c:Fin m) (j:Fin 3):(labelIds n m (.inr (c,j))).val=n+(j.val+3*c.val):=rfl

def indexed (n m:ℕ):Wired (Fin (L n m)) where
  V:=Base.Vertex n m
  E:=Base.Edge n m
  vertexType:=inferInstance
  edgeType:=inferInstance
  G:=Base.graph n m
  signal:=(labelIds n m).symm.toEmbedding.trans (Base.wired n m).signal

def record (n m:ℕ):PhysicalGraph where
  N:=Base.N n m
  M:=M n m
  L:=L n m
  src:=fun e=>Base.ids n m ((Base.graph n m).src ((edgeIds n m).symm e))
  dst:=fun e=>Base.ids n m ((Base.graph n m).dst ((edgeIds n m).symm e))
  active:=fun _=>true
  signal:=fun l=>edgeIds n m (Base.signal ((labelIds n m).symm l))

theorem sound (n m:ℕ):(record n m).Sound:=by
  refine ⟨?_,fun _=>rfl⟩
  exact (edgeIds n m).injective.comp (Base.signal_injective.comp (labelIds n m).symm.injective)

def activeEquiv (n m:ℕ):Base.Edge n m≃(record n m).Active where
  toFun e:=⟨edgeIds n m e,rfl⟩
  invFun e:=(edgeIds n m).symm e.val
  left_inv _:=Equiv.symm_apply_apply ..
  right_inv _:=Subtype.ext (Equiv.apply_symm_apply ..)

def represents (n m:ℕ):Wired.Relabel (indexed n m) ((record n m).wired (sound n m)) where
  vertex:=Base.ids n m
  edge:=activeEquiv n m
  source e:=by change Base.ids n m ((Base.graph n m).src ((edgeIds n m).symm (edgeIds n m e)))=Base.ids n m ((Base.graph n m).src e);rw [symm_apply_apply]
  target e:=by change Base.ids n m ((Base.graph n m).dst ((edgeIds n m).symm (edgeIds n m e)))=Base.ids n m ((Base.graph n m).dst e);rw [symm_apply_apply]
  signal _:=rfl

end Paper7.DegreeThreeHamiltonian.Initial
#print axioms Paper7.DegreeThreeHamiltonian.Initial.represents
