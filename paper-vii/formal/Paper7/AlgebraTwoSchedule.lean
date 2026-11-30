import Paper7.AlgebraRouteBias

/-! Explicit common finite threshold and the two square-root scales,
including floor effects for k = floor(N/6). -/

namespace Paper7.TwoSchedule
open CommonBias RouteBias
open scoped Classical
def denominator (w:ℕ):ℕ:=640000*(w.sqrt+1)
def margin (k w:ℕ):ℕ:=k/denominator w
def threshold (q:ℕ):ℕ:=528*640000^2*q^2

theorem sqrt_square {w:ℕ} (wp:0<w):(w.sqrt+1)^2≤4*w:=by
  have st:0<w.sqrt:=Nat.sqrt_pos.mpr wp
  have h:w.sqrt+1≤2*w.sqrt:=by omega
  calc
    _≤(2*w.sqrt)^2:=Nat.pow_le_pow_left h _
    _=4*w.sqrt^2:=by ring
    _≤4*w:=Nat.mul_le_mul_left _ (Nat.sqrt_le' w)

theorem ready {w q k:ℕ} (wp:0<w) (wq:w≤q) (room:threshold q≤k):
    4*(margin k w:ℚ)≤k*(3*scale w/1600) ∧
    33*q*(k:ℚ)≤(margin k w:ℚ)^2 ∧ 2≤margin k w ∧ k≤2*denominator w*margin k w:=by
  let D:=denominator w
  let m:=margin k w
  have Dp:0<D:=by dsimp [D,denominator];positivity
  have qp:0<q:=wp.trans_le wq
  have sq:D^2≤640000^2*(4*q):=by
    dsimp [D,denominator];rw [mul_pow]
    exact Nat.mul_le_mul_left _ ((sqrt_square wp).trans (Nat.mul_le_mul_left _ wq))
  have big:132*q*D^2≤k:=by
    calc
      _≤132*q*(640000^2*(4*q)):=Nat.mul_le_mul_left _ sq
      _=threshold q:=by unfold threshold;ring
      _≤k:=room
  have fine:2*D≤k:=by
    calc
      _≤132*q*D^2:=by nlinarith only [Nat.one_le_iff_ne_zero.mpr qp.ne',Nat.one_le_iff_ne_zero.mpr Dp.ne',
            Nat.mul_le_mul_left (D^2) (show 1≤q by omega),Nat.le_self_pow (by decide:2≠0) D]
      _≤k:=big
  have two:2≤m:=(Nat.le_div_iff_mul_le Dp).mpr fine
  have short:m*D≤k:=Nat.div_mul_le_self .. 
  have floor:k≤2*D*m:=by
    have rem:=Nat.mod_lt k Dp
    have eq:=Nat.div_add_mod k D
    have ge:D≤D*m:=by calc
      _=D*1:=(Nat.mul_one _).symm
      _≤D*m:=Nat.mul_le_mul_left _ (by omega)
    change D*m+k%D=k at eq
    nlinarith only [eq,rem,ge]
  have quadratic:33*q*k≤m^2:=by
    apply Nat.le_of_mul_le_mul_left (c:=4*D^2) _ (by positivity)
    calc
      _=(132*q*D^2)*k:=by ring
      _≤k^2:=by simpa [pow_two] using Nat.mul_le_mul_right k big
      _≤(2*D*m)^2:=Nat.pow_le_pow_left floor _
      _=_:=by ring
  refine ⟨?_,by exact_mod_cast quadratic,two,floor⟩
  let t:ℚ:=(w.sqrt+1:ℕ)
  have tp:0<t:=by dsimp [t];positivity
  have short':(m:ℚ)*(640000*t)≤k:=by
    dsimp only [t];exact_mod_cast (show m*(640000*(w.sqrt+1))≤k from short)
  change 4*(m:ℚ)≤k*(3*(1/(200*t))/1600)
  field_simp [tp.ne'];nlinarith only [short']

theorem original_scale {N w q:ℕ} (large:12≤N) (wp:0<w) (wq:w≤q) (room:threshold q≤N/6):
    N≤30720000*margin (N/6) w*w.sqrt:=by
  have s:=ready wp wq room
  have k:N≤12*(N/6):=by omega
  have sw:w.sqrt+1≤2*w.sqrt:=by have:=Nat.sqrt_pos.mpr wp;omega
  let m:=margin (N/6) w
  calc
    _≤12*(N/6):=k
    _≤12*(2*denominator w*m):=Nat.mul_le_mul_left _ s.2.2.2
    _≤12*(2*(640000*(2*w.sqrt))*m):=by unfold denominator;gcongr
    _=_:=by dsimp only [m];ring

theorem route {u v:ℕ} (q:Coordinates u v):0<width q ∧ width q≤Fintype.card (Coordinates u v):=by
  cases q <;> simp [width,Coordinates]

#print axioms ready
#print axioms original_scale
end Paper7.TwoSchedule
