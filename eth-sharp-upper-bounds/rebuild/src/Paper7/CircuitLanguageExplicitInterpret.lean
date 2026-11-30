import Paper7.CircuitLanguageExplicitTable
import Paper7.CircuitLanguageExplicitDecodeGate

/-! The current prefix denotes exactly the original typed gate program
at that position. An invalid earlier record remains invalid after all
later gates, including gates whose output is unused. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open CircuitEncoding SharedCircuit ExplicitGate ExplicitStack

abbrev Table (w i : ℕ):=Program (Op (Fin w)) i
def decode (w : ℕ) (R : ℕ→Record) : (i : ℕ)→Option (Table w i)
  | 0=>some .empty
  | i+1=>do
    let p←decode w R i
    let op←(R i).build w i
    return .push p op

def index_ (b i j : ℕ):=b+6*(i-(j+1))+4
def State (w i y b : ℕ) (x : Fin w→Bool) (m : ℤ→Bool) (p : Option (Table w i)):Prop:=
  (∀j : Fin w,m (y+j.val:ℕ)=x j) ∧ current m b i=p.isSome ∧
    ∀P,p=some P→∀j : Fin i,m (index_ b i j.val)=(P.run (Op.value x)) j

theorem address (w i y b : ℕ) (x : Fin w→Bool) (m : ℤ→Bool) {p : Option (Table w i)}
    (state : State w i y b x m p) (P : Table w i) (hit : p=some P) (v : Wire (Fin w) i):
    namedBit m y b w i (Code.address v)=env P x v:=by
  cases v with
  | inl j=>exact (if_pos j.isLt).trans (state.1 j)
  | inr j=>
    have h:¬w+j.val<w:=by omega
    rw [show Code.address (Sum.inr j : Wire (Fin w) i)=w+j.val from rfl,namedBit,if_neg h,Nat.add_sub_cancel_left]
    apply Eq.trans _ (state.2.2 P hit j)
    congr 1;unfold index_;omega

theorem updated (w i b y a B : ℕ) (x : Fin w→Bool) (m : ℤ→Bool) (P : Option (Table w i))
    (state : State w i y b x m P) (input_ : y+w≤b):
    let r:=fetch m a B
    let arr:=ExplicitGate.result m w i b y a B
    let next_:=stash m (b+6*i) arr
    State w (i+1) y b x next_ (do let p←P;let op←r.build w i;return .push p op):=by
  let r:=fetch m a B
  let arr:=ExplicitGate.result m w i b y a B
  let h:=b+6*i
  let next_:=stash m h arr
  let f:=namedBit m y b w i
  let ox:=decide (r.x<w+i)
  let oy:=decide (r.y<w+i)
  have valid : current next_ b (i+1)=(current m b i && r.legal ox oy):=by
    have head : current next_ b (i+1)=next_ (h+5:ℕ):=by
      simp only [current,Nat.add_eq_zero_iff,Nat.reduceEqDiff,and_false,if_false]
      congr 1
    exact head.trans (stored m h arr (5:Fin 6))
  have bit : next_ (index_ b (i+1) 0)=r.result (ox && f r.x) (oy && f r.y):=by
    have eq:index_ b (i+1) 0=h+4:=by unfold index_ h;omega
    rw [eq];exact stored m h arr (4:Fin 6)
  have prev (j : Fin i) : next_ (index_ b (i+1) j.succ.val)=m (index_ b i j.val):=by
    have eq:index_ b (i+1) j.succ.val=index_ b i j.val:=by unfold index_;change b+6*(i+1-(j.val+1+1))+4=_;omega
    rw [eq];exact old m h arr _ (by have:=j.isLt;unfold index_ h;omega)
  refine ⟨fun j=>(old m h arr (y+j.val) (by have:=j.isLt;unfold h;omega)).trans (state.1 j),?_,?_⟩
  · rw [valid,state.2.1,show r.legal ox oy=(r.build w i).isSome from admissible_iff ..]
    cases P <;>cases (r.build w i) <;>rfl
  · intro Q found
    cases hp:P with
    | none=>simp [hp] at found
    | some old_=>cases hg:r.build w i with
      | none=>simp [hp,show (fetch m a B).build w i=none from hg] at found
      | some op=>
        have result_: (Program.push old_ op : Table w (i+1))=Q:=by
          simpa [hp,show (fetch m a B).build w i=some op from hg] using found
        subst Q
        intro j
        refine Fin.cases ?_ (fun l=>?_) j
        · exact bit.trans (interpreted r w i f (env old_ x) (address w i y b x m state old_ hp) op hg)
        · exact (prev l).trans (state.2.2 old_ hp l)

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.updated

