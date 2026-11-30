import Paper7.NormalBarrierQuotientColumnFile

/-! The complete ambient matrix is produced in coordinate order. The
same bounded-space controller invokes the translated-slice computation
for each unit vector and stores just the short matrix prefix. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Column
open QuadraticVerifier RankReduction.Tape BinaryModulus BinaryModulus.Physical Gaussian
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

abbrev Positive := {p:Case // 0<p.ar.p.w}
def wide (p : Positive) := p.val.ar.p.w
def head_ (p : Positive) := Working.file_ p.val
def partial_ (p : Positive) (j : ℕ) := ((List.finRange (wide p)).take j).flatMap (fun i=>ShiftVector.bytes (Recovered.col p.val i))
def state (p : Positive) (j : ℕ) := Files.pair (head_ p) (Files.pair (tally j) (partial_ p j))
abbrev Step := Σp,Fin (wide p)
def src_ := TraceClock.from_ wide state
def target_ := TraceClock.into wide state
def task_ (p : Step) : Job := ⟨p.1.val,p.2⟩
def time (p : Positive) := q p.val*q p.val
def matrixFile (p : Positive) := QuotientFile.matrixBits (Recovered.data p.val)
def after_ (p : Positive) := Files.pair (head_ p) (matrixFile p)

theorem partial_step (p : Positive) (j : ℕ) (h : j<wide p) :
    partial_ p (j+1)=partial_ p j++ShiftVector.bytes (Recovered.col p.val ⟨j,h⟩) := by
  have lt_:j<(List.finRange (wide p)).length := by simpa only [List.length_finRange] using h
  simp only [partial_,List.take_succ_eq_append_getElem lt_,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.getElem_finRange];rfl
theorem num (p : Positive) (j : ℕ) (h : j≤wide p) : (partial_ p j).length=j*Recovered.d p.val := by
  induction j with
  | zero=>simp [partial_]
  | succ j ih=>rw [partial_step _ _ (by omega),List.length_append,ShiftVector.size,ih (by omega),Nat.succ_mul];rfl
theorem final_value (p : Positive) : partial_ p (wide p)=matrixFile p := by
  have eq_ : (List.finRange (wide p)).take (wide p)=List.finRange (wide p) := List.take_of_length_le (by simp)
  unfold partial_ matrixFile QuotientFile.matrixBits;rw [eq_];apply List.flatMap_congr;intro i _
  simp only [Recovered.data,Vector.getElem_ofFn,ShiftVector.packed_bits]

theorem widths (p : Positive) : wide p≤(head_ p).length ∧ k_ p.val≤(head_ p).length := by
  have stored : (Working.compact p.val).length≤(head_ p).length := by
    change _ ≤ (Files.pair (Working.compact p.val) _).length;rw [NativeDfsLeaf.Product.pair_size];omega
  exact ⟨(Working.w_le p.val).trans stored,(Working.k_le p.val).trans stored⟩

set_option maxHeartbeats 1300000 in
theorem round : TraceClock.Runs src_ target_ (time∘Sigma.fst) := by
  let h:=fun p : Step=>head_ p.1
  let cnt:=fun p : Step=>tally p.2.val
  let old:=fun p : Step=>partial_ p.1 p.2.val
  let data:=fun p=>Files.pair (cnt p) (old p)
  have skip:=dropOne (fun _:Step=>false) (fun p=>state p.1 p.2.val)
  have saved : Prints src_ h := skip.then_ (fst_ h data)
  have tail_:=skip.then_ (snd_ h data)
  have pos:=tail_.then_ (fst_ cnt old)
  have ask : Prints src_ (src∘task_) := saved.both pos
  let answer:=value∘task_
  let ctx:=fun p=>Files.pair (answer p) (src_ p)
  have core : TraceClock.Runs (src∘task_) answer (time∘Sigma.fst) := by
    obtain ⟨D,o,A,e,go⟩:=file;exact ⟨D,o,A,e,fun p=>go (task_ p)⟩
  let width:=fun p : Step=>tally (wide p.1)
  let inner:=Working.compact∘fun p : Step=>p.1.val
  let rows:=Working.rows_∘fun p : Step=>p.1.val
  have desc:=saved.then_ (fst_ inner rows)
  have w : Prints src_ width := (Working.fields (fun p : Step=>p.1.val) desc).2.2.1
  let new_:=fun p : Step=>tally (p.2.val+1)
  have compare_ := (pos.successor.both w).then_ (lessThan new_ width)
  let past:=fun p : Step=>decide (p.2.val+1=wide p.1)
  have flag : Prints src_ (fun p=>[past p]) := ((NativeDfsLeaf.MaskFile.choose compare_ (constant src_ [false]) (constant src_ [true]))).congr
    (fun p=>by have lim:=p.2.isLt;change (if decide ((tally (p.2.val+1)).length<(tally (wide p.1)).length) then [false] else [true])=[decide (p.2.val+1=wide p.1)]
               simp only [tally,List.length_replicate,decide_eq_true_eq];by_cases j:p.2.val+1<wide p.1 <;>simp [j,show p.2.val+1=wide p.1 ↔ ¬p.2.val+1<wide p.1 by omega])
  have prev:=snd_ answer src_
  have got:=fst_ answer src_
  have updated : Prints ctx (fun p=>partial_ p.1 (p.2.val+1)) := ((prev.then_ (tail_.then_ (snd_ cnt old))).append got).congr
    (fun p=>(partial_step p.1 p.2.val p.2.isLt).symm)
  have mf:=prev.then_ flag
  have mh:=prev.then_ saved
  have mp:=prev.then_ (pos.successor)
  have joined:=mh.both (mp.both updated)
  have post : Prints ctx target_ := (mf.append joined).congr (by intro p;rfl)
  apply TraceClock.around (fun p : Step=>Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) ask core post 1 1
  intro p
  have wk:=(widths p.1).2
  have rk:=Gaussian.small (fn_ p.1.val) (q p.1.val)
  change Recovered.d p.1.val≤k_ p.1.val at rk
  change (ShiftVector.bytes (Recovered.col p.1.val p.2)).length≤1*((false::Files.pair (head_ p.1) _).length+1)^1
  rw [ShiftVector.size,List.length_cons,NativeDfsLeaf.Product.pair_size,pow_one,one_mul]
  change Recovered.d p.1.val≤_;omega

theorem all_columns : TraceClock.Runs head_ after_ time := by
  have begin : Prints head_ (fun p=>state p 0) := (copy head_).both ((constant head_ []).both (constant head_ []))
  let end_:=fun p=>state p (wide p)
  let cursor:=fun p=>tally (wide p)
  let bits:=fun p=>partial_ p (wide p)
  let part:=fun p=>Files.pair (cursor p) (bits p)
  have raw:=((fst_ head_ part).both ((snd_ head_ part).then_ (snd_ cursor bits)))
  have post : Prints end_ after_ := raw.congr (fun p=>congrArg (Files.pair (head_ p)) (final_value p))
  apply ScaledRounds.absorb (TraceClock.repeated head_ after_ wide time state (fun p=>p.property)
    (fun p=>Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) 10 2 _ begin post round) (fun p=>(widths p).1.trans (Nat.le_succ _))
  intro p j hj
  have wl:=(widths p).1
  have rk:=Gaussian.small (fn_ p.val) (q p.val)
  change Recovered.d p.val≤k_ p.val at rk
  have prod:=Nat.mul_le_mul (hj.trans wl) (rk.trans (widths p).2)
  simp only [state,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,num p j hj]
  nlinarith

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Column
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Column.all_columns

