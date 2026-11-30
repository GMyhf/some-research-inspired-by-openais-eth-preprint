import Paper7.AlgebraPermissionGaussianDivideCore

/-! A uniform exact signed-integer division instruction for arbitrary
addresses inside a running two's-complement table. Both operands and
the entire input prefix survive for later cells. -/
namespace Paper7.PermissionGaussianWordDivide
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionGaussianNegate (end_ out)
def code_ (k a b d:ℕ):List Row:=
  let w:=k+1
  let d₂:=end_ w d
  let d₃:=end_ w d₂
  PermissionGaussianNegate.code_ w a (a+k) d++PermissionGaussianNegate.code_ w b (b+k) d₂++
    PermissionGaussianDivideCore.code_ w (out w d) (out w d₂) (a+k) (b+k) d₃

def result (k d:ℕ):=PermissionGaussianDivideCore.out (k+1) (end_ (k+1) (end_ (k+1) d))
def limit (k d:ℕ):=result k d+(k+1)
def resT (k d:Term n):=let w:=k.plus (.constant 1)
  PermissionGaussianDivideCore.outT w (PermissionGaussianNegate.endT w (PermissionGaussianNegate.endT w d))
def endT (k d:Term n):=(resT k d).plus (k.plus (.constant 1))
def emit (k a b d:Term n):Family n:=
  let w:=k.plus (.constant 1)
  let d₂:=PermissionGaussianNegate.endT w d
  let d₃:=PermissionGaussianNegate.endT w d₂
  .seq (PermissionGaussianNegate.emit w a (a.plus k) d) (.seq (PermissionGaussianNegate.emit w b (b.plus k) d₂)
    (PermissionGaussianDivideCore.emit w (PermissionGaussianNegate.oT w d) (PermissionGaussianNegate.oT w d₂)
      (a.plus k) (b.plus k) d₃))

theorem printed (k a b d:Term n) (v:Fin n→ℕ):(emit k a b d).rows v=code_ (k.eval v) (a.eval v) (b.eval v) (d.eval v):=by
  simp only [emit,Family.rows,PermissionGaussianNegate.printed,PermissionGaussianDivideCore.printed,code_,
    PermissionGaussianNegate.endT,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,
    PermissionGaussianNegate.end_,PermissionGaussianNegate.out,PermissionGaussianNegate.mux,
    PermissionGaussianNegate.scratch,Term.plus,Term.times_value,Term.eval,Bin.eval,List.append_assoc]

theorem value (k a b d:ℕ) (x y:ℤ) (m:ℤ→Bool) (nz:y≠0) (div:y∣x) (xw:x.natAbs<2^k) (yw:y.natAbs<2^k)
    (ha:a+(k+1)≤d) (hb:b+(k+1)≤d)
    (av:view m a (k+1)=encode (k+1) (x:Word (k+1))) (bv:view m b (k+1)=encode (k+1) (y:Word (k+1))):
    let R:=rows 0 m (code_ k a b d)
    (∀i:ℕ,i<d → R i=m i) ∧ view R (result k d) (k+1)=encode (k+1) ((x/y:ℤ):Word (k+1)):=by
  let w:=k+1
  let d₂:=end_ w d
  let d₃:=end_ w d₂
  let s:=rows 0 m (PermissionGaussianNegate.code_ w a (a+k) d)
  let t:=rows 0 s (PermissionGaussianNegate.code_ w b (b+k) d₂)
  have ordered (z:ℕ):z≤end_ w z:=by unfold end_ out PermissionGaussianNegate.mux PermissionGaussianNegate.scratch;omega
  have d₂ge:d≤d₂:=ordered d
  have d₃ge:d₂≤d₃:=ordered d₂
  have first (i:ℕ) (lo:i<d):s i=m i:=PermissionGaussianNegate.before w a (a+k) d m i lo
  have second (i:ℕ) (lo:i<d₂):t i=s i:=PermissionGaussianNegate.before w b (b+k) d₂ s i lo
  have saved (i:ℕ) (lo:i<d):t i=m i:=(second i (lo.trans_le d₂ge)).trans (first i lo)
  have aMag:view t (out w d) w=BitStream.low w x.natAbs []:=
    (below_view s t d₂ (out w d) w second le_rfl).trans (PermissionGaussianNegate.absolute k a d m x xw ha av)
  have bMag:view t (out w d₂) w=BitStream.low w y.natAbs []:=PermissionGaussianNegate.absolute k b d₂ s y yw (hb.trans d₂ge)
    ((below_view m s d b w first hb).trans bv)
  have signA:t (a+k:ℕ)=PermissionDivisionSign.neg x:=(saved _ (by omega)).trans (PermissionGaussianSignedWord.memory_sign k a m x xw av)
  have signB:t (b+k:ℕ)=PermissionDivisionSign.neg y:=(saved _ (by omega)).trans (PermissionGaussianSignedWord.memory_sign k b m y yw bv)
  have relax:2^k≤2^w:=Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
  obtain ⟨old,ret⟩:=PermissionGaussianDivideCore.value w (out w d) (out w d₂) (a+k) (b+k) d₃ x y t nz div
    (xw.trans_le relax) (yw.trans_le relax) (show out w d+w≤d₃ from d₃ge) le_rfl
    (by omega) (by omega) aMag bMag signA signB
  simp only [code_,rows_append]
  exact ⟨fun i lo=>(old i (by omega)).trans (saved i lo),ret⟩

#print axioms printed
#print axioms value
end Paper7.PermissionGaussianWordDivide
