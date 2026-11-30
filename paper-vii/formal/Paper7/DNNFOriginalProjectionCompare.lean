import Paper7.DNNFOriginalProjectionFields

/-! A fixed machine compares an actual variable occurrence in the
source with the actual endpoint bits in the same sparse file. Its
size parameters are file positions and lengths alone. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.ProjectionHeader
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter NativeBinary
open BitStream WordSimulation.MultiTape.Flat

def probe : Family 4:=.seq (lessTemplate (.var 0) (.var 1) (.var 2) (.var 3))
  (gateTemplate (.var 3) ((Term.var 2).plus (.var 0)) (.var 3) (· || ·))
def args (p : Parameters) (left : Tape) (x : ℕ) (right : Tape) : Fin 4→ℕ:=
  ![a p,(put p left).length,(leading p).length,(named p left x right).length]

theorem old_digit (w x c s : ℕ) (m : ℤ→Bool) (first_:x+w≤s) (second_:c+w<s) :
    rows 0 m (lessRows w x c s) (c+w:ℕ)=m (c+w:ℕ):=by
  change rows 0 (writeRow 0 m (setCarry s false)) (compareRows w x c s) (c+w:ℕ)=_
  rw [compare_old w x c s _ first_ second_.le _ second_]
  rw [setCarry,gate_value,if_neg (by exact_mod_cast (Nat.ne_of_lt second_))]

theorem implements (p : Parameters) (left : Tape) (x : Fin (p.visible+p.hidden)) (right : Tape):
    let xs:=named p left x.val right
    rows 0 (memory xs) (probe.rows (args p left x.val right)) xs.length=decide (x.val<p.visible):=by
  let v:=args p left x.val right
  let xs:=named p left x.val right
  let m:=memory xs
  let w:=a p
  let u:=(put p left).length
  let k:=(leading p).length
  let s:=xs.length
  change rows 0 m (probe.rows v) s=_
  have code_:probe.rows v=lessRows w u k s++[gate s (k+w) s (· || ·)]:=by
    rw [probe,Family.rows,less_template];rfl
  obtain ⟨u_,k_,left_,right_,high⟩:=fields p left x.val right
  have total:p.visible+p.hidden≤2^w:=Nat.le_pow_clog (by decide) _
  have hx:x.val<2^w:=x.isLt.trans_le total
  have cut:p.visible≤2^w:=(Nat.le_add_right ..).trans total
  have low_:=less_value w u k s x.val (p.visible%2^w) m u_ k_.le hx (Nat.mod_lt _ (Nat.two_pow_pos _)) left_ right_
  rw [code_,rows_append];change writeRow 0 (rows 0 m (lessRows w u k s)) (gate s (k+w) s (· || ·)) s=_
  change m (k+w:ℕ)=p.visible.testBit w at high
  rw [gate_value,if_pos rfl,low_,old_digit w u k s m u_ k_,high]
  exact unsigned w x.val p.visible hx cut

theorem physical : ∃C e : ℕ,∀(p : Parameters)(left : Tape)(x : Fin (p.visible+p.hidden))(right : Tape),
    let xs:=named p left x.val right
    let v:=args p left x.val right
    ∃t,t≤C*(xs.length+1)^e ∧ let R:=run probe.machine (probe.boot v (memory xs)) t
    R.tape ((RecordSource.Physical.Producer.rear (4+probe.recordPrinter.scratch)).slot 3) xs.length 0=decide (x.val<p.visible) ∧
    probe.machine.table[WordSimulation.MultiTape.code (WordSimulation.MultiTape.read R)]=none:=by
  obtain ⟨C,e,hw⟩:=probe.physical
  refine ⟨C,e,?_⟩;intro p left x right
  let xs:=named p left x.val right
  let v:=args p left x.val right
  obtain ⟨lo,hi,_,_,_⟩:=fields p left x.val right
  change (put p left).length+a p≤xs.length at lo
  change (leading p).length+a p<xs.length at hi
  have bound (i : Fin 4) : v i≤xs.length:=by
    fin_cases i
    · change a p≤xs.length;omega
    · change (put p left).length≤xs.length;omega
    · change (leading p).length≤xs.length;omega
    · exact le_rfl
  obtain ⟨t,ht,digits,stop⟩:=hw v xs.length bound (memory xs)
  exact ⟨t,ht,(digits xs.length).trans (implements p left x right),stop⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.ProjectionHeader
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.ProjectionHeader.physical
