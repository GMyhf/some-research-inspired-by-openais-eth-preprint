import Paper7.AlgebraPermissionGaussianStage
import Paper7.NativeBinaryPackBit

/-! Initialize both denominator words and the two status bits with
actual Boolean rows. All input matrix addresses lie below the first
written bit and keep their original data. -/
namespace Paper7.PermissionGaussianBootWords
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter PermissionGaussianOffsets

def one (w N:ℕ):=cap w N+1
def start (w N:ℕ):=one w N+w
def oneT (w N:Term u):=(capT w N).plus (.constant 1)
def startT (w N:Term u):=(oneT w N).plus w
def set (d:ℕ) (v:Bool):Row:=gate 0 0 d (fun _ _=>v)
def setT (d:Term u) (v:Bool):Family u:=gateTemplate (.constant 0) (.constant 0) d (fun _ _=>v)
def init (w N:ℕ):List Row:=let c:=cap w N;let o:=one w N;let s:=start w N
  [set c true]++bitRows w c o++copyRows w o s++[set (live w s) true,set (odd w s) false]
def emit (w N:Term u):Family u:=let c:=capT w N;let o:=oneT w N;let s:=startT w N
  .seq (.seq (.seq (setT c true) (bitTemplate w c o)) (copyTemplate w o s))
    (.seq (setT (liveT w s) true) (setT (oddT w s) false))

theorem printed (w N:Term u) (v:Fin u→ℕ):(emit w N).rows v=init (w.eval v) (N.eval v):=by
  simp only [emit,Family.rows,setT,gateTemplate,bit_template,copy_template,capT,oneT,startT,liveT,oddT,
    Term.plus,Term.times_value,Term.eval,Bin.eval,init,cap,one,start,live,odd,set,gate,List.singleton_append]

theorem two_flags (w s:ℕ) (m:ℤ→Bool):
    let R:=rows 0 m [set (live w s) true,set (odd w s) false]
    (∀j:ℕ,j<live w s → R j=m j) ∧ R (live w s)=true ∧ R (odd w s)=false:=by
  have h:live w s<odd w s:=Nat.lt_succ_self _
  simp only [rows,set,gate_value]
  refine ⟨fun j hj=>?_,?_,?_⟩ <;> simp (disch:=omega) [if_neg]

theorem result (w N:ℕ) (m:ℤ→Bool):
    let c:=cap w N;let o:=one w N;let s:=start w N;let r:=rows 0 m (init w N)
    (∀j:ℕ,j<c → r j=m j) ∧ view r o w=encode w (1:Word w) ∧ view r s w=encode w (1:Word w) ∧
      r (live w s)=true ∧ r (odd w s)=false:=by
  let c:=cap w N;let o:=one w N;let s:=start w N
  let a:=writeRow 0 m (set c true);let b:=rows 0 a (bitRows w c o);let t:=rows 0 b (copyRows w o s)
  let R:=rows 0 t [set (live w s) true,set (odd w s) false]
  have co:c<o:=Nat.lt_succ_self _
  have os:o+w=s:=rfl
  have sl:s+w=live w s:=rfl
  have true_:a c=true:=by simp [a,set,gate_value]
  have ow:view b o w=encode w (1:Word w):=by
    have h:=bit_word w c o a co;simpa only [true_,NativeBoolean.bit,if_true] using h
  have old (j:ℕ) (hj:j<c):b j=m j:=by
    change rows 0 a (bitRows w c o) j=m j
    rw [bit_old _ _ _ _ _ (by omega)];simp (disch:=omega) [a,set,gate_value,if_neg]
  have cs (j:ℕ) (hj:j<s):t j=b j:=copy_other _ _ _ _ _ (.inl hj)
  have st:view t s w=encode w (1:Word w):=(copy_value w o s b (.inl os.le)).trans ow
  have ot:view t o w=encode w (1:Word w):=(below_view b t s o w cs os.le).trans ow
  obtain ⟨saved,flag,par⟩:=two_flags w s t
  simp only [init,rows_append,rows] at *
  exact ⟨fun j hj=>(saved j (by omega)).trans ((cs j (by omega)).trans (old j hj)),
    (below_view t R (live w s) o w saved (by omega)).trans ot,
    (below_view t R (live w s) s w saved sl.le).trans st,flag,par⟩

#print axioms printed
#print axioms result
end Paper7.PermissionGaussianBootWords
