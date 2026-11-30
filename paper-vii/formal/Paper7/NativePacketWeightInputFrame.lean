import Paper7.NativePacketWeightInput

/-! Preservation of exactly the finite original input prefix transports
all packet input fields, independently of overwritten work memory. -/
namespace Paper7.NativePacketWeight
open NativeBinary NativePackets NativeTiles FiniteTiles ModeLabels SelectedRows
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionCompanionPolynomial Polynomial
open scoped Polynomial

theorem Input.frame (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B d groups K N:ℕ} {G:Layout a B} (L:TileMap G d groups) (s:Symbols B groups)
    (β:Address s d K) (p:Fin B) (g:Fin groups) (order:Fin N≃Cols L p g)
    (x:PBits L p g) (z:AlgebraWord f w ell) (H groupWidth choiceWidth:ℕ) (T:Word (a+1))
    (m out:ℤ→Bool) (codes:Fin (L.rows p g)→ℕ)
    (data:Input f hm degree L s β p g order x z H groupWidth choiceWidth T m codes)
    (saved:∀j:ℕ,j < inputT.eval (parameters w ell n a d N K H groupWidth g.val groups
      (L.rows p g) choiceWidth T.val) → out j=m j):
    Input f hm degree L s β p g order x z H groupWidth choiceWidth T out codes:=by
  let v:=parameters w ell n a d N K H groupWidth g.val groups (L.rows p g) choiceWidth T.val
  obtain ⟨sr,cr,rr,fr,_⟩:=rooms v
  have copy (b h:ℕ) (fit:b+h≤ inputT.eval v):view out b h=view m b h:=below_view m out _ b h saved fit
  refine ⟨(copy 0 (sourceT.eval v) (by omega)).trans data.source,?_,?_,?_,?_⟩
  · intro i
    have mult:=Nat.mul_le_mul_left (a+1) (show i.val+1≤L.rows p g by have:=i.isLt;omega)
    rw [Nat.mul_add,Nat.mul_one] at mult
    change rowsT.eval v+(a+1)*L.rows p g≤ inputT.eval v at rr
    exact (copy (rowsT.eval v+(a+1)*i.val) (a+1) (by omega)).trans (data.rowFields i)
  · intro i
    have bound:flagsT.eval v+i.val < inputT.eval v:=by
      change flagsT.eval v+L.rows p g≤ inputT.eval v at fr
      have:=i.isLt;omega
    exact (saved _ bound).trans (data.flags i)
  · intro i
    have mult:=Nat.mul_le_mul_left (choiceWidth+1) (show i.val+1≤L.rows p g by have:=i.isLt;omega)
    rw [Nat.mul_add,Nat.mul_one] at mult
    change choicesT.eval v+(choiceWidth+1)*L.rows p g≤ inputT.eval v at cr
    exact (copy (choicesT.eval v+(choiceWidth+1)*i.val) (choiceWidth+1) (by omega)).trans (data.choices i)
  · have eq:=input_value v
    change inputT.eval v=payloadT.eval v+w*(ell*(n+1)+(n+1)) at eq
    exact (copy (payloadT.eval v) (w*(ell*(n+1)+(n+1))) (by omega)).trans data.payload

#print axioms Input.frame
end Paper7.NativePacketWeight
