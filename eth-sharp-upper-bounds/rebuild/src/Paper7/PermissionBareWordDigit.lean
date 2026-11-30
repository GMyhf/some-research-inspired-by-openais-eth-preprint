import Paper7.PermissionBarePublicFormula

/-! Read one radix-64 word digit using its positive public place
value, with bounded quotient and remainder loops on ordinary
counters. A binary mask 2^i yields the place value 64^i. -/
namespace Paper7.PermissionBareWordDigit
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBarePublicFormula

def atDigit (h x d:Term k):Test k:=
  .some_ (x.plus (.constant 1)) (.some_ h.up
    (.eq ((h.up.up.times (((Term.constant 64).times index.up).plus d.up.up)).plus index) x.up.up))

theorem remainder (h x d:ℕ) (pos:0<h) (small:d<64):
    (∃q<x+1,∃r<h,h*(64*q+d)+r=x) ↔ x/h%64=d:=by
  constructor
  · rintro ⟨q,_,r,hr,rfl⟩;rw [Nat.mul_add_div pos,Nat.div_eq_of_lt hr,Nat.add_zero,
      Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small]
  · intro digit
    refine ⟨x/h/64,by have u:=Nat.div_le_self (x/h) 64;have w:=Nat.div_le_self x h;omega,x%h,Nat.mod_lt _ pos,?_⟩
    rw [←digit,Nat.div_add_mod,Nat.div_add_mod]

theorem at_ (h x d:Term k) (v:Fin k→ℕ) (pos:0<h.eval v) (small:d.eval v<64):
    (atDigit h x d).holds v ↔ (x.eval v)/(h.eval v)%64=d.eval v:=by
  simp only [atDigit,Test.holds,Term.lifted,Term.plus,Term.eval,Bin.eval,Term.times_value,index_value]
  exact remainder _ _ _ pos small

def same (h x y:Term k):Test k:=
  .some_ (.constant 64) (.both (atDigit h.up x.up index) (atDigit h.up y.up index))

theorem equal_ (h x y:Term k) (v:Fin k→ℕ) (pos:0<h.eval v):
    (same h x y).holds v ↔ (x.eval v)/(h.eval v)%64=(y.eval v)/(h.eval v)%64:=by
  change (∃d<64,(atDigit h.up x.up index).holds (extend v d) ∧ (atDigit h.up y.up index).holds (extend v d))↔_
  have get (z:Term k) (i:ℕ) (hi:i<64):(atDigit h.up z.up index).holds (extend v i)↔(z.eval v)/(h.eval v)%64=i:=by
    simpa only [Term.lifted,index_value] using at_ h.up z.up index (extend v i) (by rwa [Term.lifted]) (by rwa [index_value])
  constructor
  · rintro ⟨i,hi,left_,right_⟩;exact ((get x i hi).mp left_).trans ((get y i hi).mp right_).symm
  · intro eq
    have bound:((y.eval v)/(h.eval v))%64<64:=Nat.mod_lt _ (by decide)
    exact ⟨_,bound,(get x _ bound).mpr eq,(get y _ bound).mpr rfl⟩

def sixth (m:Term k):Term k:=let c:=(m.times m).times m;c.times c
theorem sixth_value (m:Term k) (v:Fin k→ℕ):(sixth m).eval v=(m.eval v)^6:=by simp only [sixth,Term.times_value];ring
theorem scale (m:Term k) (v:Fin k→ℕ) (bit_:m.eval v=2^j):(sixth m).eval v=64^j:=by
  rw [sixth_value,bit_,←pow_mul,Nat.mul_comm, pow_mul];rfl

theorem read_word (word:Fin a→Fin 64) (i:Fin a):
    (finFunctionFinEquiv word).val/64^i.val%64=(word i).val:=by
  let n:=finFunctionFinEquiv word
  exact congrArg (fun f:Fin a→Fin 64=>(f i).val) ((finFunctionFinEquiv : (Fin a→Fin 64)≃_).symm_apply_apply word)

end Paper7.PermissionBareWordDigit
#print axioms Paper7.PermissionBareWordDigit.read_word
