import Paper7.AlgebraPermissionGaussianPivotPhase

/-! Scan each real current-column word once in increasing physical
row order. Preserve all earlier one-hot flags and the whole operand
bank, including the all-zero singular branch. -/
set_option maxHeartbeats 1400000
namespace Paper7.PermissionGaussianPivotScan
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianPivotPhase PermissionGaussianPivotBits
def init (w d:ℕ):List Row:=zeroRows w d++[setCarry (prefix_ w d 0) false]
def stages (w d:ℕ) (address:ℕ→ℕ) (n:ℕ):List Row:=
  (List.range n).flatMap fun i=>code_ w (address i) d i
def code (w d:ℕ) (address:ℕ→ℕ) (n:ℕ):List Row:=init w d++stages w d address n

def emitter (w d n:Term u) (address:Term (u+1)):Family u:=.seq (zeroTemplate w d)
  (.seq (gateTemplate (.constant 0) (.constant 0) (prefT w d (.constant 0)) (fun _ _=>false))
    (.each n (emit w.up address d.up (.var (Fin.last u)))))

theorem printed (w d n:Term u) (address:Term (u+1)) (v:Fin u→ℕ):(emitter w d n address).rows v=
    code (w.eval v) (d.eval v) (fun i=>address.eval (extend v i)) (n.eval v):=by
  simp only [emitter,Family.rows,zero_template,gateTemplate,PermissionGaussianPivotPhase.printed,prefT,prefix_,Term.plus,
    Term.times_value,Term.eval,Bin.eval,Term.lifted,extend,Fin.lastCases_last,code,init,stages,
    setCarry,gate,List.append_assoc,List.singleton_append]

theorem initial (w d:ℕ) (m:ℤ→Bool):
    let s:=rows 0 m (init w d)
    (∀i:ℕ,i<d → s i=m i) ∧ view s d w=BitStream.low w 0 [] ∧ s (prefix_ w d 0)=false:=by
  simp only [init,rows_append,rows,prefix_,Nat.mul_zero,Nat.add_zero]
  let t:=rows 0 m (zeroRows w d)
  have keep (i:ℕ) (lo:i<d+w):writeRow 0 t (setCarry (d+w) false) i=t i:=by
    simp (disch:=omega) [setCarry,gate_value,if_neg]
  exact ⟨fun i lo=>(keep i (by omega)).trans (map_old w _ _ d _ m i lo),
    (below_view t _ (d+w) d w keep le_rfl).trans (zero_value w d m),by simp [setCarry,gate_value]⟩

theorem result (w d:ℕ) (address data_:ℕ→ℕ) (n:ℕ) (m:ℤ→Bool)
    (fit:∀ i < n, address i+w≤d) (bound:∀ i < n, data_ i<2^w)
    (src:∀ i < n, view m (address i) w=BitStream.low w (data_ i) []):
    let s:=rows 0 m (code w d address n)
    let p:=fun i=>decide (0<data_ i)
    (∀i:ℕ,i<d → s i=m i) ∧ view s d w=BitStream.low w 0 [] ∧
      s (prefix_ w d n)=seen p n ∧ ∀ i < n, s (mark w d i)=flag p i:=by
  induction n with
  | zero=>
    have z:=initial w d m
    simpa only [code,stages,List.range_zero,List.flatMap_nil,List.append_nil,seen,Nat.not_lt_zero,
      false_implies,implies_true,and_true] using z
  | succ n ih=>
    let p (i:ℕ):=decide (0<data_ i)
    let s:=rows 0 m (code w d address n)
    obtain ⟨saved,zero_,prefix_,prior⟩:=ih
      (fun i hi=>fit i (by omega)) (fun i hi=>bound i (by omega)) (fun i hi=>src i (by omega))
    change s (PermissionGaussianPivotPhase.prefix_ w d n)=seen p n at prefix_
    have entry:= (below_view m s d (address n) w saved (fit n (by omega))).trans (src n (by omega))
    obtain ⟨lower,current,following⟩:=run_ w (address n) d n s (data_ n) (fit n (by omega))
      (bound n (by omega)) zero_ entry
    have all_:code w d address (n+1)=code w d address n++code_ w (address n) d n:=by
      simp [code,stages,List.range_succ,List.append_assoc]
    rw [all_,rows_append]
    have beyond:d+w≤cmp w d n:=by unfold PermissionGaussianPivotPhase.cmp PermissionGaussianPivotPhase.prefix_;omega
    refine ⟨fun i lo=>(lower i (by omega)).trans (saved i lo),
      (below_view s _ (cmp w d n) d w lower beyond).trans zero_,?_,?_⟩
    · rw [following,prefix_];rfl
    · intro i hi
      obtain h|rfl:=Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · rw [lower (mark w d i) (by unfold mark PermissionGaussianPivotPhase.cmp PermissionGaussianPivotPhase.prefix_;omega)];exact prior i h
      · rw [current,prefix_];rfl

#print axioms printed
#print axioms result
end Paper7.PermissionGaussianPivotScan
