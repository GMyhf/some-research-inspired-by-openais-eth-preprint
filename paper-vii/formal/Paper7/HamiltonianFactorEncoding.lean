import Paper7.HamiltonianWeightsFamily
import Paper7.ExactOneCNF
import Paper7.CNFRenumber

/-! Finite-domain factor sums: exactly one physical value bit at each
variable and exactly one tuple bit at each factor. A selected tuple implies
its true incident values, so the Boolean extension of a state is unique. -/
noncomputable section
namespace Paper7.HamiltonianFactor
open DefinitionalCNF TreeDescent MvPolynomial
open scoped BigOperators Classical
variable {V F A:Type} [Fintype V] [Fintype F] [Fintype A] {a:ℕ}
abbrev Tuple (a:ℕ) (A:Type):=Fin a→A
abbrev Bit (V F A:Type) (a:ℕ):=(V×A)⊕(F×Tuple a A)

abbrev ys (v:V) (u:A):Bit V F A a:=.inl (v,u)
abbrev ts (f:F) (t:Tuple a A):Bit V F A a:=.inr (f,t)
abbrev state (ports:F→Fin a→V) (x:V→A):Bit V F A a→Bool:=
  Sum.elim (fun z=>decide (z.2=x z.1)) (fun z=>decide (z.2=x∘ports z.1))

def all_ {J B:Type} [Fintype J] (G:J→CNF B):CNF B:=Finset.univ.toList.flatMap G

theorem all_iff {J B:Type} [Fintype J] (G:J→CNF B) (s:B→Bool):
    Holds (all_ G) s↔∀j,Holds (G j) s:=by simp [all_,Holds,List.mem_flatMap];aesop

def single {B J:Type} [Fintype J] (v:J→B):CNF B:=rename v (ExactOneCNF.formula Finset.univ)
theorem single_iff {B J:Type} [Fintype J] (v:J→B) (z:B→Bool):
    Holds (single v) z ↔ ∃!j,z (v j)=true:=by
  simp [single,holds_rename,ExactOneCNF.holds_iff,Function.comp_def]

def implication {B:Type} (p q:B):CNF B:=[[(p,false),(q,true)]]
theorem imp_value {B:Type} (p q:B) (z:B→Bool):Holds (implication p q) z ↔ (z p=true→z q=true):=by
  simp only [implication,Holds,List.mem_singleton,forall_eq,clauseValue,List.any_cons,List.any_nil,literalValue]
  cases z p <;>cases z q <;>decide

def formula (ports:F→Fin a→V):CNF (Bit V F A a):=
  all_ (fun v:V=>single (ys (F:=F) (a:=a) (A:=A) v)) ++
  all_ (fun f:F=>single (ts (V:=V) (a:=a) (A:=A) f)) ++
  all_ (fun z:F×Tuple a A×Fin a=>implication (ts z.1 z.2.1) (ys (ports z.1 z.2.2) (z.2.1 z.2.2)))

theorem formula_iff (ports:F→Fin a→V) (z:Bit V F A a→Bool):
    Holds (formula ports) z ↔ (∀v,∃!u,z (ys v u)=true) ∧
      (∀f,∃!t,z (ts f t)=true) ∧
      ∀f t i,z (ts f t)=true→z (ys (ports f i) (t i))=true:=by
  simp [formula,holds_append,all_iff,single_iff,imp_value]

theorem state_valid (ports:F→Fin a→V) (x:V→A):Holds (formula ports) (state ports x):=by
  rw [formula_iff];refine ⟨?_,?_,?_⟩
  · intro v;exact ⟨x v,by simp [state],fun _ u=>of_decide_eq_true u⟩
  · intro f;exact ⟨x∘ports f,by simp [state],fun _ t=>of_decide_eq_true t⟩
  · intro f t i h;have same:t=x∘ports f:=of_decide_eq_true h
    exact decide_eq_true (congrFun same i)

def decode (ports:F→Fin a→V) (z:{z:Bit V F A a→Bool//Holds (formula ports) z}) (v:V):A:=
  Classical.choose (((formula_iff ports z.val).mp z.property).1 v).exists

theorem decoded (ports:F→Fin a→V) (z:{z:Bit V F A a→Bool//Holds (formula ports) z}) :
    state ports (decode ports z)=z.val:=by
  obtain ⟨var_,fac_,ok⟩:=(formula_iff ports z.val).mp z.property
  have picked (v:V):z.val (ys v (decode ports z v))=true:=Classical.choose_spec (var_ v).exists
  have unique (v:V) (u:A):z.val (ys v u)=true ↔ u=decode ports z v:=
    ⟨fun h=>(var_ v).unique h (picked v),fun h=>h ▸ picked v⟩
  funext bit;apply Bool.eq_iff_iff.mpr
  rcases bit with ⟨v,u⟩|⟨f,t⟩
  · exact (decide_eq_true_iff).trans (unique v u).symm
  · change decide (t=(decode ports z)∘ports f)=true ↔ _
    rw [decide_eq_true_iff]
    have good (t':Tuple a A) (h:z.val (ts f t')=true):t'=(decode ports z)∘ports f:=
      funext fun i=>(unique _ _).mp (ok f t' i h)
    refine ⟨fun eq=>?_,good t⟩
    obtain ⟨t',hit,_⟩:=fac_ f
    rw [eq,←good t' hit];exact hit

def models (ports:F→Fin a→V):(V→A)≃{z:Bit V F A a→Bool//Holds (formula ports) z} where
  toFun x:=⟨state ports x,state_valid ports x⟩
  invFun:=decode ports
  left_inv x:=by
    funext v;let z: {z:Bit V F A a→Bool//Holds (formula ports) z}:=⟨state ports x,state_valid ports x⟩
    have h:=Classical.choose_spec (((formula_iff ports z.val).mp z.property).1 v).exists
    exact of_decide_eq_true h
  right_inv z:=Subtype.ext (decoded ports z)

end Paper7.HamiltonianFactor
#print axioms Paper7.HamiltonianFactor.models
