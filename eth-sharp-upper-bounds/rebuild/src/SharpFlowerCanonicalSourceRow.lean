import SharpFlowerUnits
import SharpFlowerPolarityWire
import CanonicalRagged

set_option autoImplicit false
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalSource
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativePhysicalSlots.Stream Paper7.PermissionBareRecordRelation Paper7.NativeBinary
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat Interpreter
open Paper7.CircuitLanguages Paper7.ReductionLanguages


/-- Sender literal codes carry positive in the odd bit, unlike the
local even-positive literal mask. The exporter reads the paired original
addresses directly, then emits canonical negative before positive. -/
def codes (x : UnitsRequest) : List ℕ :=
  (List.finRange x.vars).flatMap (fun i=>
    (if oddLit i∈x.H then [(evenLit i).val] else [])++
    (if evenLit i∈x.H then [(oddLit i).val] else []))

private theorem frame_unary (n : ℕ) :
    SharpUpper.Canonical.frame (SharpUpper.Canonical.unary n)=List.replicate (2*n) true++[true,false,false] := by
  induction n with
  | zero=>rfl
  | succ j ih =>
    change true::true::SharpUpper.Canonical.frame (SharpUpper.Canonical.unary j)=_
    rw [ih,show 2*(j+1)=2*j+2 by omega]
    rw [List.replicate_succ,List.replicate_succ]
    simp only [List.cons_append]

private def codePiece (j : ℕ) : Word := true::SharpUpper.Canonical.frame (SharpUpper.Canonical.unary j)

private theorem row_pieces (s : List ℕ) :
    SharpUpper.Canonical.encodeList SharpUpper.Canonical.unary s=s.flatMap codePiece++[false] := by
  induction s with
  | nil=>rfl
  | cons a as ih => simp only [SharpUpper.Canonical.encodeList,ih,List.flatMap_cons,codePiece,List.cons_append,List.append_assoc]

private def nterm : Term 1 := .var 0
private def slots : Term 1 := nterm.plus nterm
private def cap : Term 1 := (slots.plus slots).plus (.constant 1)
private def ev : Term 2 := index.plus index
private def od : Term 2 := ev.plus (.constant 1)
private def codePlan (p : Term 2) : Plan 2 :=
  .seq (literal [true]) (.seq (many (p.plus p) true) (literal [true,false,false]))
private def perVar : Plan 2 :=
  .seq (.guard_ (.read od) (codePlan ev)) (.guard_ (.read ev) (codePlan od))
private def plan : Plan 1 := .seq (times nterm perVar) (literal [false])

private theorem cap_value (x : UnitsRequest) : cap.eval (fun _ : Fin 1=>x.vars)=4*x.vars+1 := by
  simp only [cap,slots,nterm,Term.plus,Term.eval,Bin.eval]
  omega

private theorem actual_value (x : UnitsRequest) :
    text_ (4*x.vars+1) (memory x.input) (4*x.vars+1) plan (fun _ : Fin 1=>x.vars)=
      SharpUpper.Canonical.encodeList SharpUpper.Canonical.unary (codes x) := by
  let v := fun _ : Fin 1=>x.vars
  let s := 4*x.vars+1
  let m := memory x.input
  have piece (i : ℕ) (p : Term 2) (j : Fin (2*x.vars)) (eq : p.eval (extend v i)=j.val) :
      text_ s m s (codePlan p) (extend v i)=codePiece j.val := by
    have len : (p.plus p).eval (extend v i)=2*j.val := by
      simp [Term.plus,Term.eval,Bin.eval,eq,Nat.two_mul]
    have ok : (p.plus p).eval (extend v i)≤s := by
      rw [len]
      have b := j.isLt
      unfold s
      omega
    unfold codePlan codePiece
    rw [text_,literal_,text_,many_ _ _ _ _ _ _ ok,len,literal_,frame_unary]
    rfl
  have at_ (i : Fin x.vars) :
    text_ s m s perVar (extend v i.val)=
      (((if oddLit i∈x.H then [(evenLit i).val] else [])++
        (if evenLit i∈x.H then [(oddLit i).val] else [])).flatMap codePiece) := by
    have e : ev.eval (extend v i.val)=(evenLit i).val := by
      simp [ev,evenLit,Term.plus,Term.eval,Bin.eval,index_value]
    have o : od.eval (extend v i.val)=(oddLit i).val := by
      simp [od,ev,oddLit,Term.plus,Term.eval,Bin.eval,index_value]
    have read (j : Fin (2*x.vars)) : m j.val=decide (j∈x.H) := by
      rw [show m=memory x.input from rfl,memory_at x.input ⟨j.val,by simp [UnitsRequest.input,bits]⟩]
      simp [UnitsRequest.input,bits]
    have test (p : Term 2) (j : Fin (2*x.vars)) (h : p.eval (extend v i.val)=j.val) :
        (Rel.read p).holds (extend v i.val) m s ↔ j∈x.H := by
      rw [Rel.holds,h,read]
      have small : j.val<s := by have b:=j.isLt; unfold s;omega
      simp only [decide_eq_true_eq,true_and,small]
    have le := piece i.val ev (evenLit i) e
    have ro := piece i.val od (oddLit i) o
    rw [perVar,text_,text_,text_]
    by_cases a : evenLit i∈x.H <;> by_cases b : oddLit i∈x.H <;>
      simp [test _ _ e,test _ _ o,a,b,le,ro]
  unfold plan
  rw [text_,repeat_ _ _ _ _ _ _ (show nterm.eval v≤s from by change x.vars≤4*x.vars+1;omega),literal_,
    row_pieces,codes,List.flatMap_assoc]
  have ranks : (List.finRange x.vars).map Fin.val=List.range x.vars := by
    apply List.ext_getElem
    · simp
    · intro j _ _
      simp
  rw [show nterm.eval v=x.vars from rfl,←ranks,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro j _
  exact at_ j

/-- Ordinary single-row exporter to the exact canonical ragged-CNF
clause encoding. It emits original signed values and no ghost codes. -/
theorem actual_row :
    Prints (fun x : UnitsRequest=>pair (tally x.vars) x.input)
      (fun x=>SharpUpper.Canonical.encodeList SharpUpper.Canonical.unary (codes x)) := by
  let src := fun x : UnitsRequest=>pair (tally x.vars) x.input
  let v := fun x : UnitsRequest=>fun _ : Fin 1=>x.vars
  have a : Prints src (fun x=>tally x.vars) := fst_ _ _
  have b : Prints src UnitsRequest.input := snd_ _ _
  have req := Files.frame src (by decide : 1≤252) v UnitsRequest.input (fun _=>a) b
  obtain ⟨Z,o,p,A,e,clock,go⟩ := physical (by decide : 1≤252) (.empty : Family 1) plan cap cap
  apply req.raw clock
  intro x
  have h := go (v x) x.input (show 0<cap.eval (v x) from (cap_value x).symm ▸ Nat.succ_pos _)
  apply h.trans
  simp only [Family.rows,rows]
  rw [cap_value]
  exact actual_value x

#print axioms actual_row
end ETHSharpOuter.SparseDfs.Flower.CanonicalSource
