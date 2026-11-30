import Paper7.CircuitOracleThinDecision
import Paper7.CircuitOracleWidthPrinterLower

/-! A polynomial envelope on the actual single-query transitions
after reparametrizing by the length of the required exponential
padding. The preliminary width computation is still charged on n. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinQuery
open ReductionLanguages Filter

def padBound (k N : ℕ) := (seededCost N+(CountFee.clockBound k N+(3*(N+2)^k+1)))+
  (1+4*(7*N+2)+(1+((10*N+5)*(4*N)+2+3*N)))
def envelope (c k N : ℕ) := N+1+(WidthReader.price N (N+1)+1+(2*N+1)+1+
  (fee c N+1+N+1+padBound k N)+3)

theorem envelope_poly (c k : ℕ) : PolyBound (envelope c k) := by
  change PolyBound (fun N=>N+1+((N+1+1+1+(N+1)*(10*N+5+2))+1+(2*N+1)+1+
    ((c+2+(10*N+3+(c+2)))+1+N+1+
      ((7*N+2+(2+1+1)+((k+1)*(10*(N+2)+6)*(N+2)^k+(3*(N+2)^k+1)))+
        (1+4*(7*N+2)+(1+((10*N+5)*(4*N)+2+3*N)))))+3))
  repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow

theorem fits (H : WidthMachine.Computes w) (c k n N : ℕ)
    (prep : ThinInput.fileTime H c n≤N) (row : n≤N) (width : ThinInput.value w c n≤N)
    (power : 2^(4*ThinInput.value w c n)≤N) : total H c k n≤envelope c k N := by
  let v:=ThinInput.value w c n
  have digits : Fields.width v≤N+1 := Nat.add_le_add_right ((Nat.log2_le_self v).trans width) 1
  have clock : PowerCounter.clock (n+2) k≤CountFee.clockBound k N := by
    apply (PowerCounter.clock_bound _ _ (by omega)).trans
    unfold CountFee.clockBound
    gcongr
  have pads : padFee n v k≤padBound k N := by
    dsimp only [padFee,padBound,seededCost,Padding.clockCost]
    gcongr
  change ThinInput.fileTime H c n+1+(charge c k n v+3)≤envelope c k N
  dsimp only [charge,envelope,WidthReader.price,fee]
  gcongr

theorem absorbs (h : Stage.Thin.Hypotheses w) (H : WidthMachine.Computes w) (c k : ℕ) :
    ∃K,∀ᶠn in atTop,total H c k n≤2^(K*(ThinInput.value w c n+1)) := by
  have W:=GatePrinter.thin_polynomial h
  have log:=Gates.Lower.thin_log h
  have wide:=Stage.Thin.diverges h 32
  have budget:=Gates.Lower.fraction w _ (ThinInput.polynomial H c W) log wide
  have row:=Gates.Lower.fraction w id PolyBound.identity log wide
  obtain ⟨a,b,cap⟩:=envelope_poly c k
  refine ⟨a+5*b,?_⟩
  filter_upwards [budget,row] with n save small
  let v:=ThinInput.value w c n
  let N:=2^(4*v)
  have less : n≤ThinInput.square n c := by
    unfold ThinInput.square ThinInput.base
    rw [pow_two]
    exact (show n≤n+c+2 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  have top : w n≤v := h.mono less
  have p : 2^(w n/16)≤N := Nat.pow_le_pow_right (by decide) (by omega)
  have V : v≤N := (Nat.lt_two_pow_self (n:=v)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have f:=fits H c k n N (save.trans p) (small.trans p) V le_rfl
  have pos : 0<N := Nat.two_pow_pos _
  have lift : N+1≤2^(4*v+1) := by rw [pow_succ];change N+1≤N*2;omega
  have coeff : a≤2^a := Nat.lt_two_pow_self.le
  calc
    total H c k n ≤ a*(N+1)^b := f.trans (cap N)
    _ ≤ 2^a*(2^(4*v+1))^b := Nat.mul_le_mul coeff (Nat.pow_le_pow_left lift b)
    _ = 2^(a+(4*v+1)*b) := by rw [pow_add 2 a ((4*v+1)*b),pow_mul 2 (4*v+1) b]
    _ ≤ 2^((a+5*b)*(v+1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)

end Paper7.CircuitLanguages.Relativized.Counter.ThinQuery
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinQuery.absorbs
