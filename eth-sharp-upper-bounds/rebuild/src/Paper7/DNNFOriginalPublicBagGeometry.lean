import Paper7.DNNFOriginalPublicBagControl
import Paper7.WordMultiTapeCounterProducts

/-! From five physical input head lengths, compute the last raw field,
the carry address and the workspace address. Products are genuine
nested counter loops. All intermediate scratch heads return to zero. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Geometry
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call BagControl

def state (x L c t a w q : ℕ) (out : List RecordSource.Sym) : Store RecordSource.Sym 9:=⟨regs x L c t a w q,out⟩
def prepare : Stmt RecordSource.Sym 9:=.seq (productAdd 6 4 0 7 8) (.seq (copyAdd 1 2 8)
  (.seq (productAdd 5 4 2 7 8) (.seq (copyAdd 2 3 8) (.seq (copyAdd 4 3 8) (.inc 3)))))
def prepTime (L a w q : ℕ):=productTime q a+(7*L+2+(productTime w a+(7*location L a w+2+(7*a+2+1))))

theorem set_zero (x L c t a w q z : ℕ) (out : List RecordSource.Sym) :
    (state x L c t a w q out).set 0 z=state z L c t a w q out:=by
  ext i
  · fin_cases i <;> simp [state,regs,Store.set,update]
  · rfl
theorem set_two (x L c t a w q z : ℕ) (out : List RecordSource.Sym) :
    (state x L c t a w q out).set 2 z=state x L z t a w q out:=by
  ext i
  · fin_cases i <;> simp [state,regs,Store.set,update]
  · rfl
theorem set_three (x L c t a w q z : ℕ) (out : List RecordSource.Sym) :
    (state x L c t a w q out).set 3 z=state x L c z a w q out:=by
  ext i
  · fin_cases i <;> simp [state,regs,Store.set,update]
  · rfl

theorem computed (x L a w q : ℕ) (out : List RecordSource.Sym) :
    Does prepare (state x L 0 0 a w q out) (prepTime L a w q)
      (state (location x a q) L (location L a w) (location L a (w+1)) a w q out):=by
  let X:=location x a q
  let C:=location L a w
  let S:=state x L 0 0 a w q out
  let A:=state X L 0 0 a w q out
  let B:=state X L L 0 a w q out
  let D:=state X L C 0 a w q out
  let E:=state X L C C a w q out
  let F:=state X L C (C+a) a w q out
  have h0 : Does (productAdd 6 4 0 7 8) S (productTime q a) A:=by
    have h:=multiplied S 6 4 0 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    change Does _ _ _ (S.set 0 X) at h
    simpa only [S,set_zero] using h
  have h1 : Does (copyAdd 1 2 8) A (7*L+2) B:=by
    have h:=copied A 1 2 8 (by decide) (by decide) (by decide) rfl
    change Does _ _ _ (A.set 2 (0+L)) at h
    simpa only [A,set_two,Nat.zero_add] using h
  have h2 : Does (productAdd 5 4 2 7 8) B (productTime w a) D:=by
    have h:=multiplied B 5 4 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl
    change Does _ _ _ (B.set 2 C) at h
    simpa only [B,set_two] using h
  have h3 : Does (copyAdd 2 3 8) D (7*C+2) E:=by
    have h:=copied D 2 3 8 (by decide) (by decide) (by decide) rfl
    change Does _ _ _ (D.set 3 (0+C)) at h
    simpa only [D,set_three,Nat.zero_add] using h
  have h4 : Does (copyAdd 4 3 8) E (7*a+2) F:=by
    have h:=copied E 4 3 8 (by decide) (by decide) (by decide) rfl
    change Does _ _ _ (E.set 3 (C+a)) at h
    simpa only [E,set_three] using h
  have h5 : Does (.inc 3) F 1 (F.set 3 (C+a+1)):=Does.inc ..
  have plus : C+a+1=location L a (w+1):=by simp [C,location,Nat.succ_mul,Nat.add_assoc]
  rw [show F.set 3 (C+a+1)=state X L C (location L a (w+1)) a w q out from by simp only [F,set_three,plus]] at h5
  exact Does.seq h0 (Does.seq h1 (Does.seq h2 (Does.seq h3 (Does.seq h4 h5))))

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Geometry
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagScan.Geometry.computed
