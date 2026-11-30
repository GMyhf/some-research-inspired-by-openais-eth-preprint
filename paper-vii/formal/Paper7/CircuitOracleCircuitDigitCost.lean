import Paper7.CircuitOracleCircuitDigitAddress

namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
open Preparation Probes ReductionLanguages

def scale (s : ℕ):=4*(s+1)
def multiplier (K D s : ℕ):=let n:=scale s;K*(n+1)^D+2*n+2+(n+3)^2+4+n+1
theorem multiplier_poly (K D : ℕ):PolyBound (multiplier K D):=by
  unfold multiplier scale;dsimp only
  repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
theorem sized (s j : ℕ) (hj:j≤s):size s j≤scale s:=by
  unfold size scale
  rw [Fields.field_size];unfold Fields.width
  have hj':=Nat.log2_le_self j
  omega
theorem charge_le (a : Exponent):∃K D,∀s B w j,B≤s→w≤s→j≤s→
    let mul:=multiplier K D s*2^(a.ticks w)
    1≤mul ∧ size s j≤mul ∧ (size s j+3)^2*2^(a.ticks w)≤mul ∧ localTime a s B w j≤mul:=by
  obtain ⟨K,D,bound⟩:=CircuitPad.rate a
  refine ⟨K,D,?_⟩
  intro s B w j hB hw hj
  let n:=scale s
  let v:=size s j
  let h:=(Fields.natField j).length
  let e:=2^(a.ticks w)
  have hv:v≤n:=sized s j hj
  have hh:h≤n:=by change h+s≤n at hv;omega
  have hn:s≤n:=by dsimp [n,scale];omega
  have ratio:=bound v B w 1 n hv (hB.trans hn) (hw.trans hn) (by dsimp [n,scale];omega)
  change runtime a v B w 1≤K*(n+1)^D*e at ratio
  have orig:digitTime a v B w h≤runtime a v B w 1+2*n+2:=by unfold digitTime runtime digitRead readFee;omega
  have he:1≤e:=Nat.one_le_two_pow
  have lift (c : ℕ):c≤c*e:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left c he
  have poly:localTime a s B w j≤(K*(n+1)^D+2*n+2+(n+3)^2+4)*e:=by
    change digitTime a v B w h+(v+3)^2*e+4≤_
    have q:(v+3)^2*e≤(n+3)^2*e:=by gcongr
    nlinarith only [orig,ratio,q,lift (2*n+2+4)]
  change 1≤multiplier K D s*e ∧ v≤multiplier K D s*e ∧ (v+3)^2*e≤multiplier K D s*e ∧ _
  have m:(K*(n+1)^D+2*n+2+(n+3)^2+4)≤multiplier K D s:=by change _≤K*(n+1)^D+2*n+2+(n+3)^2+4+n+1;omega
  have mn:n≤multiplier K D s:=by change n≤_+n+1;omega
  have m1:1≤multiplier K D s:=by change 1≤K*(n+1)^D+2*n+2+(n+3)^2+4+n+1;omega
  have mq:(v+3)^2≤multiplier K D s:=by apply le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right hv 3) 2);change _≤K*(n+1)^D+2*n+2+(n+3)^2+4+n+1;omega
  exact ⟨m1.trans (lift _),hv.trans (mn.trans (lift _)),Nat.mul_le_mul_right e mq,poly.trans (Nat.mul_le_mul_right e m)⟩
end Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitScan.charge_le

