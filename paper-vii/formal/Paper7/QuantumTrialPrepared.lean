import Paper7.QuantumTrialSourceWords
import Paper7.QuantumTrialBranch

/-! Parse the four signed words and real fair prefix from one RAM.
Both powers and prefix ordinals are produced inside the same execution.
The words are kept alive for both independent endpoint comparisons. -/
namespace Paper7.QuantumTrialSource
open QuantumTrialProgram QuantumSurd QuantumComparison QuantumDyadic NativeBinary FinitePrecision
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat CircuitLanguages.Preparation
def H:Term 2:=.var 0
def T:Term 2:=.var 1
def W:Term 2:=width (heightT H T)
def wordAt (j:ℕ):Term 2:=W.times (.constant j)
def S:Term 2:=wordAt 4
def B:Term 2:=S.plus T
def J:Term 2:=B.plus W
def D:Term 2:=J.plus W
def key:Source→Term 2
  | .parent false=>wordAt 0 | .parent true=>wordAt 1
  | .child false=>wordAt 2 | .child true=>wordAt 3
  | .place=>B | .digits=>J
def prepared:Family 2:=.seq (placeProgram W T B) (digitsProgram W T S J)
def params (h t:ℕ):Fin 2→ℕ:=![h,t]
theorem at_ (h t j:ℕ):(wordAt j).eval (params h t)=width_ h t*j:=Term.times_value ..
theorem spaces (h t:ℕ):
    let v:=params h t;let w:=width_ h t
    W.eval v=w ∧ S.eval v=4*w ∧ B.eval v=4*w+t ∧ J.eval v=4*w+t+w ∧ D.eval v=4*w+t+w+w:=by
  let v:=params h t;let w:=width_ h t
  have ss:S.eval v=4*w:=(at_ h t 4).trans (Nat.mul_comm _ _)
  change W.eval v=w ∧ S.eval v=4*w ∧ S.eval v+t=4*w+t ∧ S.eval v+t+w=4*w+t+w ∧ S.eval v+t+w+w=4*w+t+w+w
  exact ⟨rfl,ss,by rw [ss],by rw [ss],by rw [ss]⟩
theorem generated (h:ℕ) (p a:Pair) (bs:List Bool):
    let v:=params h bs.length;let w:=W.eval v;let m:=memory (original h p a bs)
    let out:=rows 0 m (prepared.rows v)
    (∀s,(key s).eval v+w≤D.eval v) ∧
      ∀s,view out ((key s).eval v) w=encode w (input p a bs.length (extendIndex 0 bs) s:Word w):=by
  let t:=bs.length;let v:=params h t;let w:=width_ h t
  let m:=memory (original h p a bs)
  obtain ⟨wv,sv,bv,jv,dv⟩:=spaces h t
  have ht:T.eval v=t:=rfl
  have wide:t+1≤w:=by change t+1≤2*(h+t+1)+2+1;omega
  have r:=read_ h p a bs
  let m1:=rows 0 m ((placeProgram W T B).rows v)
  have power:=place_ W T B v m (by rw [ht,wv];exact wide)
  have coins:view m1 (S.eval v) t=view m (S.eval v) t:=below_view m m1 _ _ _ power.1 (by rw [sv,bv])
  have ord:ResidueSlices.number m1 (S.eval v) t=extendIndex 0 bs:=by
    apply NativeBinaryFieldNumber.exact _ _ _ _ (padded bs).2
    rw [coins,NativeBinaryFieldNumber.canonical,sv,r.2]
  have idx:=digits_ W T S J v m1 (by rw [sv,ht,jv];omega) (by rw [ht,wv];omega)
  have kept (i:ℕ) (hi:i<4):view (rows 0 m1 ((digitsProgram W T S J).rows v)) ((wordAt i).eval v) (W.eval v)=encode (W.eval v) (entry p a i:Word (W.eval v)):=by
    have limit_:w*i+w≤4*w:=by have order:=Nat.mul_le_mul_left w hi;rw [Nat.mul_succ,Nat.mul_comm w 4] at order;exact order
    have off_:(wordAt i).eval v=w*i:=at_ h t i
    change view _ ((wordAt i).eval v) (W.eval v)=encode (W.eval v) _
    rw [off_,wv]
    change view _ (w*i) w=encode w _
    exact (below_view m1 _ _ _ _ idx.1 (by rw [jv];omega)).trans
      ((below_view m m1 _ _ _ power.1 (by rw [bv];omega)).trans (r.1 i hi))
  change (∀s,(key s).eval v+W.eval v≤D.eval v) ∧ ∀s,view (rows 0 m (prepared.rows v)) ((key s).eval v) (W.eval v)=encode (W.eval v) (input p a t (extendIndex 0 bs) s:Word (W.eval v))
  simp only [prepared,Family.rows,rows_append]
  constructor
  · intro s;cases s with
    | parent b=>
      cases b
      · change (wordAt 0).eval v+W.eval v≤D.eval v;rw [at_,wv,dv];omega
      · change (wordAt 1).eval v+W.eval v≤D.eval v;rw [at_,wv,dv];omega
    | child b=>
      cases b
      · change (wordAt 2).eval v+W.eval v≤D.eval v;rw [at_,wv,dv];omega
      · change (wordAt 3).eval v+W.eval v≤D.eval v;rw [at_,wv,dv];omega
    | place=>change B.eval v+W.eval v≤D.eval v;rw [bv,wv,dv];omega
    | digits=>exact le_rfl
  · intro s;cases s with
    | parent b=>cases b
                · exact kept 0 (by decide)
                · exact kept 1 (by decide)
    | child b=>cases b
               · exact kept 2 (by decide)
               · exact kept 3 (by decide)
    | place=>
      have h_:= (below_view m1 _ _ _ _ idx.1 (show B.eval v+W.eval v≤J.eval v from le_rfl)).trans power.2
      simpa only [input,Int.cast_natCast] using h_
    | digits=>
      have h_:=idx.2;rw [ht,ord] at h_
      simpa only [input,Int.cast_natCast] using h_
#print axioms generated
end Paper7.QuantumTrialSource
