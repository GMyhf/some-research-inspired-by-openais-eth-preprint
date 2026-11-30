import Paper7.DNNFOriginalPublicCellParameters

/-! Each of the four sparse-cell stages is invoked from the same six
permanent parameters. Argument loading and cleanup occur in the machine
and are included in the bound for each call. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode
open Stmt Call

def bank (x y c d t a : ℕ) (out : List RecordSource.Sym) :=
  pack (parameters x y c d t a) (emptyStore (h := 8) out)
def overhead_ (t a : ℕ):=overhead 8 (maxAddress t a) W

theorem compare_call (rev : Bool) (x y c d t a : ℕ) (out : List RecordSource.Sym)
    (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    let X:=if rev then y else x
    let Y:=if rev then x else y
    let T:=if rev then t+3 else t
    ∃u,u≤overhead_ t a+Compare.bound T a ∧ Does (invoke Compare.generate (compareArgs rev)) (bank x y c d t a out) u
      (bank x y c d t a (out++Compare.file (Compare.program X Y T a))) := by
  let X:=if rev then y else x
  let Y:=if rev then x else y
  let T:=if rev then t+3 else t
  have xfit : X+a≤T:=by cases rev <;> simp [X,T] <;> omega
  have yfit : Y+a≤T:=by cases rev <;> simp [Y,T] <;> omega
  obtain ⟨n,hn,run_⟩:=Compare.counted X Y T a xfit yfit out
  let p:=parameters x y c d t a
  let S:=Compare.active (X+a) (Y+a) T 0 (out++Compare.file (Compare.program X Y T a))
  have matched : Does Compare.generate (loadedStore p (compareArgs rev) out) n S:=by rw [compare_fields];exact run_
  have big : t+6≤maxAddress t a:=by dsimp [maxAddress,arena,startDigits,flagBase];omega
  have top : T≤t+3:=by cases rev <;> simp [T]
  have cap (i : Fin 8) : S.reg i≤maxAddress t a:=by fin_cases i <;> simp [S,Compare.active] <;> omega
  obtain ⟨u,hu,res⟩:=invocation Compare.generate (compareArgs rev) p out S n (maxAddress t a) W matched
    (parent_cap x y c d t a hx hy hc hd) cap (compare_fit rev)
  exact ⟨u,hu.trans (Nat.add_le_add_left hn _),res⟩

def keyPins (i : Fin 4) : Fin 8:=⟨i.val,i.isLt.trans (by decide)⟩
def flagKernel:=Flat.Relative.emit flags keyPins 4 6 7
def flagCost (t a : ℕ):=3*(flags.gates+3)*(10*maxAddress t a+flags.gates+3+5)+1

theorem flag_call (x y c d t a : ℕ) (out : List RecordSource.Sym)
    (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    ∃u,u≤overhead_ t a+flagCost t a ∧ Does (invoke flagKernel flagArgs) (bank x y c d t a out) u
      (bank x y c d t a (out++Compare.file (Flat.Relative.instantiated flags (keys c d t) (flagBase t)))) := by
  let p:=parameters x y c d t a
  let S:=flagBank c d t out
  let e:=Flat.Relative.references flags keyPins 4
  let n:=Stmt.Offset.cost S.reg e
  let out':=out++Compare.file (Flat.Relative.instantiated flags (keys c d t) (flagBase t))
  let dest:Writer.Bank:={S with out:=out'}
  have big : flagBase t≤maxAddress t a:=by dsimp [maxAddress,arena,startDigits];omega
  have caps (i : Fin 8) : S.reg i≤maxAddress t a:=by fin_cases i <;> simp [S,flagBank] <;> unfold flagBase at * <;> omega
  have refs : S.reg ∘ keyPins=keys c d t:=by funext i;fin_cases i <;> rfl
  have hot (i : Fin 4) : keyPins i≠6:=by fin_cases i <;> decide
  have cold (i : Fin 4) : keyPins i≠7:=by fin_cases i <;> decide
  have h:=Flat.Relative.emit_rows flags keyPins 4 6 7 S (by decide) (by decide) (by decide) hot cold rfl rfl
  rw [refs] at h
  have matched : Does flagKernel (loadedStore p flagArgs out) n dest:=by rw [flag_fields];exact h
  have fee:=Flat.Relative.fee_bound flags keyPins 4 S.reg (maxAddress t a) caps
  obtain ⟨u,hu,res⟩:=invocation flagKernel flagArgs p out dest n (maxAddress t a) W matched
    (parent_cap x y c d t a hx hy hc hd) caps flag_fit
  exact ⟨u,hu.trans (Nat.add_le_add_left fee _),res⟩

theorem payload_call (x y c d t a : ℕ) (out : List RecordSource.Sym)
    (hx : x+a≤t) (hy : y+a≤t) (hc : c<t) (hd : d<t) :
    let q:=payloadRows x y (flagAt t 0) (flagAt t 1) (startDigits t) a
    ∃u,u≤overhead_ t a+Writer.cost (startDigits t) a ∧ Does (invoke Writer.generate payloadArgs) (bank x y c d t a out) u
      (bank x y c d t a (out++Compare.file q)) := by
  let p:=parameters x y c d t a
  let b:=startDigits t
  let best:=flagAt t 0
  let extra:=flagAt t 1
  have low : t≤b:=by dsimp [b,startDigits,flagBase];omega
  have best_ : best≤b:=by dsimp [best,b,flagAt,startDigits];omega
  have extra_ : extra≤b:=by dsimp [extra,b,flagAt,startDigits];omega
  obtain ⟨n,hn,run_⟩:=Writer.loop x y best extra b a out (hx.trans low) (hy.trans low) best_ extra_
  let dst:=Writer.active (x+a) (y+a) best extra (arena b a) 0 (out++Compare.file (payloadRows x y best extra b a))
  have matched : Does Writer.generate (loadedStore p payloadArgs out) n dst:=by rw [payload_fields];exact run_
  have large : b≤maxAddress t a:=Nat.le_add_right _ _
  have top : arena b a=maxAddress t a:=rfl
  have caps (i : Fin 8) : dst.reg i≤maxAddress t a:=by fin_cases i <;> simp [dst,Writer.active] <;> omega
  obtain ⟨u,hu,res⟩:=invocation Writer.generate payloadArgs p out dst n (maxAddress t a) W matched
    (parent_cap x y c d t a hx hy hc hd) caps payload_fit
  exact ⟨u,hu.trans (Nat.add_le_add_left hn _),res⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Cell.Hardware.payload_call
