import Paper7.CircuitLanguageExplicitGateBounds
import Paper7.CircuitLanguageExplicitEffects

namespace Paper7.CircuitLanguages.Preparation.ExplicitGate
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree ResidueVerdict ExplicitStack

theorem fetch_stable (m p : ℤ→Bool) (N a B : ℕ) (eq : agree N p m) (fit : a+6+2*B≤N):
    fetch p a B=fetch m a B:=by
  unfold fetch;congr 1
  all_goals first | exact eq _ (by omega) | exact number_stable _ _ _ _ _ eq (by omega)

theorem locate_bit (a W w i y b : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    let p:=ExplicitAddress.numeric m (a.eval v) (W.eval v)
    let bound:=w.eval v+i.eval v
    let bit:=named y.up b.up w.up i.up (ResidueSlices.index k)
    (Test.locate a W (w.plus i) (.fixed true)).value v m=decide (p<bound) ∧
      (Test.locate a W (w.plus i) bit).value v m=(decide (p<bound) && namedBit m (y.eval v) (b.eval v) (w.eval v) (i.eval v) p):=by
  constructor
  · change (_ && true)=_;exact Bool.and_true _
  · simp only [Test.value,named_value,Term.lifted,ResidueSlices.index,Term.plus,Term.eval,Bin.eval,extend,Fin.lastCases_last]

def current (m : ℤ→Bool) (b i : ℕ):Bool:=if i=0 then true else m (b+6*i-1:ℕ)
def result (m : ℤ→Bool) (w i b y a B : ℕ):List Bool:=
  let r:=fetch m a B
  let ox:=decide (r.x<w+i)
  let oy:=decide (r.y<w+i)
  let vx:=ox && namedBit m y b w i r.x
  let vy:=oy && namedBit m y b w i r.y
  [ox,oy,vx,vy,r.result vx vy,current m b i && r.legal ox oy]

theorem gate (w i b y a width : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (input_ : y.eval v+w.eval v≤(start b i).eval v)
    (bound : w.eval v+i.eval v≤(start b i).eval v) (field : a.eval v+6+2*width.eval v≤(start b i).eval v) :
    let H:=(start b i).eval v
    memory v (cells w i b y a width) H m=stash m H (result m (w.eval v) (i.eval v) (b.eval v) (y.eval v) (a.eval v) (width.eval v)):=by
  let h:=start b i
  let H:=h.eval v
  let r:=fetch m (a.eval v) (width.eval v)
  let n:=w.eval v+i.eval v
  let ox:=decide (r.x<n)
  let oy:=decide (r.y<n)
  let how:=namedBit m (y.eval v) (b.eval v) (w.eval v) (i.eval v)
  let vx:=ox && how r.x
  let vy:=oy && how r.y
  let px:=offset a 6
  let py:=px.plus width
  have hx:px.eval v=a.eval v+6:=rfl
  have hy:py.eval v=a.eval v+6+width.eval v:=rfl
  have xSafe:=locate_safe w i b y px width v H input_ le_rfl bound (by change a.eval v+6+width.eval v≤(start b i).eval v;omega)
  have ySafe:=locate_safe w i b y py width v H input_ le_rfl bound (by change a.eval v+6+width.eval v+width.eval v≤(start b i).eval v;omega)
  have saved (t : Test k) (xs : List Bool) (valid : t.safe v H):
      t.value v (stash m H xs)=t.value v m:=stable t h v m _ valid (old m H xs)
  apply effects v m H [] (cells w i b y a width)
  refine ⟨(locate_bit px width w i y b v m).1,?_,?_,?_,?_,?_,trivial⟩
  · exact (saved _ [ox] ySafe.1).trans (locate_bit py width w i y b v m).1
  · exact (saved _ [ox,oy] xSafe.2).trans (locate_bit px width w i y b v m).2
  · exact (saved _ [ox,oy,vx] ySafe.2).trans (locate_bit py width w i y b v m).2
  · let xs:List Bool:=[ox,oy,vx,vy]
    let st:=stash m H xs
    change (truth a h).value v st=r.result vx vy
    rw [op_value a h v st (width.eval v),fetch_stable m st H _ _ (old m H xs) field]
    have x_:st (H+2:ℕ)=vx:=stored m H xs (2:Fin 4)
    have y_:st (H+3:ℕ)=vy:=stored m H xs (3:Fin 4)
    rw [show h.eval v=H from rfl,x_,y_]
  · let xs:List Bool:=[ox,oy,vx,vy,r.result vx vy]
    let st:=stash m H xs
    change (good a h b i).value v st=(current m (b.eval v) (i.eval v) && r.legal ox oy)
    rw [good_value a h b i v st (width.eval v),fetch_stable m st H _ _ (old m H xs) field]
    have x_:st (H+0:ℕ)=ox:=stored m H xs (0:Fin 5)
    have y_:st (H+1:ℕ)=oy:=stored m H xs (1:Fin 5)
    rw [show h.eval v=H from rfl,x_,y_]
    unfold current
    by_cases first:i.eval v=0
    · rw [if_pos first,if_pos first]
    · rw [if_neg first,if_neg first]
      exact congrArg (fun z=>z && r.legal ox oy) (old m H xs (b.eval v+6*i.eval v-1) (by change _<b.eval v+6*i.eval v;omega))

end Paper7.CircuitLanguages.Preparation.ExplicitGate
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitGate.gate


