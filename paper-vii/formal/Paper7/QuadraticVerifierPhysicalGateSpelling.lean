import Paper7.QuadraticVerifierPhysicalGateQueries
import Paper7.NativeBinaryView

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open SharedCircuit TruthCNF CircuitEncoding NativeBinary

def page (B : ℕ):{n : ℕ}→Program (Op (Fin w)) n→Fin n→List Bool
  | 0,.empty,i=>i.elim0
  | _+1,.push p g,i=>Fin.cases (Code.put B g) (page B p) i
theorem page_length (B : ℕ) (p : Program (Op (Fin w)) n) (j : Fin n):(page B p j).length=6+2*B:=by
  induction p with
  | empty=>exact j.elim0
  | push p g ih=>cases j using Fin.cases with | zero=>exact Code.put_length B g | succ i=>exact ih i

theorem pages (B : ℕ) (p : Program (Op (Fin w)) n) (m : ℤ→Bool) (a : ℕ):
    view m a (n*(6+2*B))=Code.block B p ↔ ∀j : Fin n,view m (a+j.val*(6+2*B)) (6+2*B)=page B p j:=by
  let W:=6+2*B
  induction p generalizing a with
  | empty=>exact ⟨fun _ j=>j.elim0,fun _=>by simp [view,Code.block]⟩
  | @push n p g ih=>
    have spelling:view m a ((n+1)*W)=view m a W++view m (a+W) (n*W):=by
      rw [Nat.succ_mul,Nat.add_comm (n*W),view_append]
    have offset (j : Fin n):a+j.succ.val*W=a+W+j.val*W:=by rw [Fin.val_succ,Nat.succ_mul];omega
    change view m a ((n+1)*W)=Code.put B g++Code.block B p ↔ _
    rw [spelling];constructor
    · intro h;obtain ⟨head_,tail_⟩:=List.append_inj h (by rw [view_length,Code.put_length])
      intro j;cases j using Fin.cases with
      | zero=>simpa only [Fin.val_zero,Nat.zero_mul,Nat.add_zero,page,Fin.cases_zero] using head_
      | succ j=>change view m (a+j.succ.val*W) W=page B p j;rw [offset];exact (ih (a+W)).mp tail_ j
    · intro h
      have head_:=h 0;change view m (a+0*W) W=Code.put B g at head_;simp only [Nat.zero_mul,Nat.add_zero] at head_
      rw [head_,(ih (a+W)).mpr (fun j=>by
        have hj:=h j.succ;change view m (a+j.succ.val*W) W=page B p j at hj
        rw [offset] at hj;exact hj)]

def zeros (B : ℕ):Code.field B 0=List.replicate B false:=by
  induction B with
  | zero=>rfl
  | succ B ih=>
    have one:=Nat.two_pow_pos B
    simpa only [Code.field,List.ofFn_succ,FiniteThreshold.digits,Fin.cases_zero,Fin.cases_succ,decide_eq_false (by omega : ¬2^B≤0),
      Nat.zero_mod,List.replicate_succ,List.cons.injEq,true_and] using congrArg (List.cons false) ih

def constantPage (B : ℕ) (b : Bool):List Bool:=[false,false,b,false,false,false]++(List.replicate (2*B) false)
theorem constant_page (B : ℕ) (b : Bool):Code.put (w:=w) (n:=n) B (.constant b)=constantPage B b:=by
  simp only [Code.put,zeros,constantPage,List.append_assoc,List.replicate_add,two_mul]
theorem page_override (B : ℕ) (p : Program (Gate (Fin w)) n) (f : Fin n→Option Bool) (j : Fin n):
    page B (table p f) j=match f j with | some b=>constantPage B b | none=>page B (table p (fun _=>none)) j:=by
  induction p with
  | empty=>exact j.elim0
  | push p g ih=>
    cases j using Fin.cases with
    | zero=>change Code.put B (override (f 0) (operator g))=_
            cases h:f 0 with | some b=>exact constant_page B b | none=>rfl
    | succ j=>exact ih (fun i=>f i.succ) j

def byte (xs : List Bool) (j : ℕ):=(xs[j]?).getD false
theorem fill_byte (n j : ℕ):byte (List.replicate n false) j=false:=by
  by_cases h:j<n
  · simp [byte,List.getElem?_eq_getElem (by simpa using h : j<(List.replicate n false).length)]
  · simp [byte,List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h : (List.replicate n false).length≤j)]
theorem constant_byte (B : ℕ) (b : Bool) (j : ℕ):byte (constantPage B b) j=(if j=2 then b else false):=by
  cases j with | zero=>rfl | succ j=>
   cases j with | zero=>rfl | succ j=>
    cases j with | zero=>rfl | succ j=>
     cases j with | zero=>rfl | succ j=>
      cases j with | zero=>rfl | succ j=>
       cases j with | zero=>rfl | succ j=>exact fill_byte _ _

theorem byte_view (m : ℤ→Bool) (a w : ℕ) (xs : List Bool) (hx : view m a w=xs) (j : ℕ) (lt : j<w):
    m (a+j:ℕ)=byte xs j:=by
  subst xs;rw [view_ofFn];simp [byte,lt]

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.pages
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.constant_byte
