import Paper7.PermissionBareHeaderBytes
import Paper7.NativeUnaryHeaderFormula
import Paper7.NativeOneHotParameter
import Paper7.NativePaddedParameter
import Paper7.WordMultiTapeFamilyWindow

/-! The original bare binary clause file initializes any four-parameter
row program. Only the measured length is present initially. The unary
delimiter and the two true MSB-first integers are read before the
continuation runs, even when it overwrites the original source bytes. -/
namespace Paper7.PermissionBareHeader
open NativeBinary DefinitionalCNF PermissionIndexedFile CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree ResidueSlices
open scoped Matrix

def lengthTerm:Term 1:=.var 0
def layout:Fin 4→Term 4:=![.var 1,.var 3,.var 0,.var 2]
def rearrange (F:Family 4):Family 4:=Family.Window.place F layout (.constant 0)
def second (F:Family 4) (limit keep:Term 1):Family 3:=
  let b:Term 3:=(index 1).up
  NativePaddedParameter.code (rearrange F) limit.up.up ((b.plus (.constant 1)).plus b) b keep.up.up
def first_ (F:Family 4) (limit keep:Term 1):Family 2:=
  let b:=index 1
  NativePaddedParameter.code (second F limit keep) limit.up (b.plus (.constant 1)) b keep.up
def floor_ (keep:Term 1):Term 1:=(keep.plus lengthTerm).plus (.constant 1)
def program (F:Family 4) (limit keep:Term 1):Family 1:=
  NativeOneHotParameter.code (first_ F limit keep) (lengthTerm.plus (.constant 1)) (floor_ keep) (NativeUnaryHeader.test (index 1))
def dims {n:ℕ} (F:CNF (Fin n)):Fin 4→ℕ:=![width n F.length,F.length,(write F).length,n]

theorem permutes (F:Family 4) (l b x c:ℕ) (m:ℤ→Bool) (j:ℕ):
    rows 0 m ((rearrange F).rows (extend (extend (extend (fun _:Fin 1=>l) b) x) c)) j=
    rows 0 m (F.rows ![b,c,l,x]) j:=by
  let v:=extend (extend (extend (fun _:Fin 1=>l) b) x) c
  have args:Family.Window.args layout v=![b,c,l,x]:=by funext i;fin_cases i <;> rfl
  have h:Corresponds (fun i:ℕ=>0+i) m m:=by intro i;change m (0+i:ℕ)=m i;rw [Nat.zero_add]
  have t:=(Family.Window.run_exact F layout (.constant 0) v m m h).1 j
  simpa only [args,Term.eval,Nat.zero_add] using t

theorem from_bytes {n:ℕ} (A:CNF (Fin n)) (F:Family 4) (limit keep:Term 1)
    (v:Fin 1→ℕ) (length:v 0=(write A).length) (fits:n≤limit.eval v) (fitsRows:A.length≤limit.eval v):
    agree (keep.eval v) (rows 0 (memory (write A)) ((program F limit keep).rows v))
      (rows 0 (memory (write A)) (F.rows (dims A))):=by
  let L:=(write A).length;let B:=width n A.length;let m:=memory (write A)
  let v₁:=extend v B;let v₂:=extend v₁ n;let v₃:=extend v₂ A.length
  have end_:lengthTerm.eval v=L:=length
  have wsmall:B<L:=(limits A).1
  have inside:(keep.eval v)<(floor_ keep).eval v:=by change _<keep.eval v+v 0+1;omega
  have fence:let U:=(NativeOneHotParameter.flagBase (first_ F limit keep) (lengthTerm.plus (.constant 1)) (floor_ keep)).eval v
      (floor_ keep).eval v<U:=NativeFieldChoice.live_bound .. 
  have raw:=numbers A
  have selected:=NativeOneHotParameter.chosen (first_ F limit keep) (lengthTerm.plus (.constant 1)) (floor_ keep)
    (NativeUnaryHeader.test (index 1)) v m B (by change B<v 0+1;omega)
    (by intro u hu;apply NativeUnaryHeader.safe;have uu:(index 1).eval (extend v u)=u:=by rfl
        rw [uu];change u<v 0+1 at hu;change keep.eval v+v 0+1<_ at fence;omega)
    (by intro u _;apply Bool.eq_iff_iff.mpr;rw [NativeUnaryHeader.tested,decide_eq_true_eq]
        exact correct_width A u)
  have values:=NativePaddedParameter.selected (second F limit keep) limit.up ((index 1).plus (.constant 1)) (index 1)
    keep.up v₁ m n (by simpa only [v₁,Term.lifted] using fits) raw.1
  have counts:=NativePaddedParameter.selected (rearrange F) limit.up.up
    ((((index 1).up).plus (.constant 1)).plus (index 1).up) (index 1).up keep.up.up v₂ m A.length
    (by simpa only [v₂,v₁,Term.lifted] using fitsRows) raw.2
  have one:=NativeFieldChoice.live_bound (second F limit keep) (NativePaddedParameter.count limit.up) keep.up v₁
  have two:=NativeFieldChoice.live_bound (rearrange F) (NativePaddedParameter.count limit.up.up) keep.up.up v₂
  have vf:v=fun _=>L:=by funext i;fin_cases i;exact length
  intro j hj
  calc
    _=rows 0 m ((first_ F limit keep).rows v₁) j:=selected j (hj.trans (inside.trans fence))
    _=rows 0 m ((second F limit keep).rows v₂) j:=values j (by rw [Term.lifted] at one;exact hj.trans one)
    _=rows 0 m ((rearrange F).rows v₃) j:=counts j (by simp only [v₂,v₁,Term.lifted] at two;exact hj.trans two)
    _=rows 0 m (F.rows (dims A)) j:=by
      rw [show v₃=extend (extend (extend (fun _:Fin 1=>L) B) n) A.length by dsimp only [v₃,v₂,v₁];rw [vf]]
      exact permutes F _ _ _ _ m j

end Paper7.PermissionBareHeader
#print axioms Paper7.PermissionBareHeader.from_bytes
