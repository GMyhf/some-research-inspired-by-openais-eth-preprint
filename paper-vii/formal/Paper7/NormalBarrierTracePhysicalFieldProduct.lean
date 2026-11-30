import Paper7.NormalBarrierTracePhysicalProduct

/-! The completed physical high-to-low scan equals multiplication in the
actual quotient by the chosen monic modulus, including reducible trials. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical
open QuadraticVerifier QuotientRecovery.BinaryBasis RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat

theorem product_prefix_congr (m a r:Row (d+1)) (x y:ℕ→F) (j:ℕ) (eq:∀i<j,x i=y i):
    productPrefix m a r x j=productPrefix m a r y j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [productPrefix,productPrefix,eq j (by omega),ih (fun i hi=>eq i (by omega))]

theorem multiplier (m a:Row (d+1)) (k:ℕ) (b:Fin k→F):
    productPrefix m a (zeroWord _) (indexed b) k=(multiplyBits m a k b).1:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have early (i:ℕ) (hi:i<k):indexed b i=indexed (b∘Fin.succ) i:=by
      simp only [indexed,dif_pos hi,dif_pos (by omega:i<k+1),Function.comp_apply]
      congr 1;apply Fin.ext;change k+1-1-i=(k-1-i)+1;omega
    have low:indexed b k=b 0:=by simp [indexed]
    rw [productPrefix,low,product_prefix_congr m a _ _ _ k early,ih]
    by_cases zero:b 0=0
    · simp only [plusIf,multiplyBits,zero,if_true]
    · simp only [plusIf,multiplyBits,zero,if_false]

theorem field_product (n q a b zero base:Term k) (v:Fin k→ℕ) (m:ℤ→Bool)
    (modulus x y:Row (d+1)) (size_:n.eval v=d+1)
    (room:q.eval v+(d+1)≤base.eval v ∧ a.eval v+(d+1)≤base.eval v ∧ b.eval v+(d+1)≤base.eval v ∧ zero.eval v<base.eval v)
    (mod_:Encodes m (q.eval v) modulus) (xx:Encodes m (a.eval v) x) (yy:Encodes m (b.eval v) y)
    (flag:m (zero.eval v)=false) (init:Encodes m (base.eval v) (zeroWord (d+1))):
    let out:=rows 0 m ((productWord n q a b n zero base).rows v)
    let result:=(multiply modulus x y).1
    agree (base.eval v) out m ∧ Encodes out (base.eval v+((d+1)+(d+1))*(d+1)) result ∧
      decode modulus result=decode modulus x*decode modulus y:=by
  have run_:=product_written n q a b n zero base v m modulus x (zeroWord _) (entry y)
    size_ size_ room mod_ xx yy flag init
  rw [multiplier] at run_
  exact ⟨run_.1,run_.2,(multiply_exact modulus x y).1⟩

end Paper7.NormalBarrier.BinaryModulus.Physical
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.field_product
