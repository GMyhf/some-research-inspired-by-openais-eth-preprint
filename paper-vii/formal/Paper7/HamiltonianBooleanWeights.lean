import Paper7.HamiltonianFactorFamily
import Paper7.HamiltonianOpenFactors

/-! Turning a group of formal inputs into existentially summed Boolean
inputs requires one actual Boolean variable for each witness bit. A used
weight Y_j becomes a true-bit guard, retaining the correct multiplicity
of every unused Boolean witness. -/
noncomputable section
namespace Paper7.HamiltonianBooleanWeights
open HamiltonianFactor HamiltonianNetwork HamiltonianWeights DefinitionalCNF MvPolynomial TreeDescent
open scoped BigOperators Classical
variable {I J K V:Type} [Field K]

def bitMap (y:J→Bool):MvPolynomial (I⊕J) K→+*MvPolynomial I K:=
  eval₂Hom C (Sum.elim X (fun j=>C (BooleanSection.bitValue (y j))))

def erase : Wire K (I⊕J)→Wire K I
  | .inl (.inl i)=>.inl i
  | .inl (.inr _)=>.inr 1
  | .inr c=>.inr c

def guard (u:Wire K (I⊕J)) (y:J→Bool):Prop:=match u with
  | .inl (.inr j)=>y j=true
  | _=>True

theorem specialized (u:Wire K (I⊕J)) (y:J→Bool):
    bitMap y (Wire.evalMap C X u)=if guard u y then Wire.evalMap C X (erase u) else 0:=by
  rcases u with (i|j)|c
  · simp [bitMap,erase,guard,Wire.evalMap]
  · cases h:y j <;>simp [bitMap,erase,guard,Wire.evalMap,h,BooleanSection.bitValue]
  · simp [bitMap,erase,guard,Wire.evalMap]

def restriction (w:V→Bool→Wire K (I⊕J)) (i:V×Bool):CNF (V⊕J):=
  match w i.1 i.2 with
  | .inl (.inr j)=>[[(.inl i.1,!i.2),(.inr j,true)]]
  | _=>[]

omit [Field K] in
theorem restricted (w:V→Bool→Wire K (I⊕J)) (i:V×Bool) (x:V→Bool) (y:J→Bool):
    Holds (restriction w i) (Sum.elim x y) ↔ (x i.1=i.2→guard (w i.1 i.2) y):=by
  rcases i with ⟨v,b⟩;unfold restriction;dsimp only
  cases h:w v b with
  | inr c=>simp [Holds,guard]
  | inl u=>cases u with
    | inl j=>simp [Holds,guard]
    | inr j=>
      simp only [Holds,List.mem_singleton,forall_eq,clauseValue,List.any_cons,List.any_nil,literalValue,guard,Sum.elim_inl,Sum.elim_inr]
      cases b <;>cases x v <;>cases y j <;>decide

variable [Fintype V] [Fintype J]
def original (F:CNF V) (w:V→Bool→Wire K (I⊕J)):CNF (V⊕J):=
  DefinitionalCNF.rename Sum.inl F++all_ (restriction w)
def weight (w:V→Bool→Wire K (I⊕J)) (i:V⊕J) (b:Bool):Wire K I:=
  i.elim (fun v=>erase (w v b)) (fun _=>.inr 1)

omit [Field K] [Fintype J] in
theorem holds (F:CNF V) (w:V→Bool→Wire K (I⊕J)) (x:V→Bool) (y:J→Bool):
    Holds (original F w) (Sum.elim x y) ↔ Holds F x ∧ ∀v,guard (w v (x v)) y:=by
  rw [original,holds_append,holds_rename,all_iff]
  constructor
  · rintro ⟨old,r⟩;refine ⟨old,fun v=>(restricted w (v,x v) x y).mp (r (v,x v)) rfl⟩
  · rintro ⟨old,fit⟩;refine ⟨old,?_⟩;rintro ⟨v,b⟩
    apply (restricted ..).mpr;intro h;change x v=b at h;subst b;exact fit v

theorem allModels {S R:Type} [Fintype S] [AddCommMonoid R] (q:S→Prop) (f:S→R):
    (∑x:{x//q x},f x.val)=∑x:S,if q x then f x else 0:=by
  rw [←Finset.sum_filter,Finset.sum_subtype _ (p:=q) (by simp)]

theorem value (F:CNF V) (w:V→Bool→Wire K (I⊕J)):
    (∑z:{z//Holds (original F w) z},∏k,Wire.evalMap C X (weight w k (z.val k)))=
    ∑y:J→Bool,bitMap y (∑x:{x//Holds F x},∏v,Wire.evalMap C X (w v (x.val v))):=by
  let f:=fun z:V⊕J→Bool=>∏k,Wire.evalMap C X (weight w k (z k))
  trans ∑z : V⊕J → Bool, if Holds (original F w) z then f z else 0
  · exact (allSum (fun _=>rfl)).trans (allModels _ f)
  rw [split_sum (S:=V) (T:=J) (fun z=>if Holds (original F w) z then f z else 0),Finset.sum_comm];apply Finset.sum_congr rfl;intro y _
  rw [map_sum]
  trans ∑x:V→Bool,if Holds F x then (bitMap y) (∏v,Wire.evalMap C X (w v (x v))) else 0
  swap
  · exact (allModels _ _).symm.trans (allSum (fun _=>rfl))
  unfold f
  apply Finset.sum_congr rfl;intro x _
  rw [holds,map_prod,Fintype.prod_sum_type]
  have prod_:(∏(j:J),Wire.evalMap C X (weight w (.inr j) (y j)))=1:=by simp [weight,Wire.evalMap]
  simp only [Sum.elim_inl,Sum.elim_inr]
  rw [prod_,mul_one]
  simp_rw [specialized]
  by_cases old:Holds F x
  · simp only [old,true_and,if_true]
    by_cases ok:∀v,guard (w v (x v)) y
    · rw [if_pos ok];apply Finset.prod_congr rfl;intro i _;rw [if_pos (ok i)];rfl
    · rw [if_neg ok];push_neg at ok;obtain ⟨v,bad⟩:=ok
      symm;exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg bad)
  · simp [old]

end Paper7.HamiltonianBooleanWeights
#print axioms Paper7.HamiltonianBooleanWeights.value
