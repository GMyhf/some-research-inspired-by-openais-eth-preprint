import Paper7.NativeAKSBoundedCertificate
import Paper7.NativeModularAffine

namespace Paper7.NativeAKSMachine
open NativeAKS WordSimulation.MultiTape CounterCode.Stmt.Emitter

def orderT (L:Term h):Term h:=((Term.constant 16).times L).times L
def heightT (L:Term h):Term h:=L.times (((orderT L).times (orderT L)).plus (.constant 1))
def limitT (L:Term h):Term h:=
  ((Term.constant 16).times ((heightT L).plus (.constant 2))).times ((heightT L).plus (.constant 2))
def widthT (L:Term h):Term h:=
  ((((limitT L).plus (L.times (orderT L))).plus (L.times L)).plus ((Term.constant 2).times L)).plus (.constant 16)

theorem order_value (L:Term h) (v:Fin h→ℕ):(orderT L).eval v=orderBudget (L.eval v):=by
  simp only [orderT,Term.times_value,Term.eval,orderBudget,pow_two]
  ring

theorem height_value (L:Term h) (v:Fin h→ℕ):
    (heightT L).eval v=obstructionHeight (L.eval v) (orderBudget (L.eval v)):=by
  simp only [heightT,Term.times_value,Term.plus,Term.eval,Bin.eval,order_value,obstructionHeight]

theorem limit_value (L:Term h) (v:Fin h→ℕ):(limitT L).eval v=primeLimit (L.eval v):=by
  simp only [limitT,Term.times_value,Term.plus,Term.eval,Bin.eval,height_value,
    primeLimit,NormalBarrier.Isolation.cap,pow_two]
  ring

theorem width_value (L:Term h) (v:Fin h→ℕ):
    (widthT L).eval v=primeLimit (L.eval v)+L.eval v*orderBudget (L.eval v)+L.eval v*L.eval v+2*L.eval v+16:=by
  simp only [widthT,Term.plus,Term.eval,Bin.eval,Term.times_value,limit_value,order_value]

theorem width_bounds (L:Term h) (v:Fin h→ℕ):
    0<(widthT L).eval v ∧ L.eval v≤(widthT L).eval v ∧
      L.eval v*L.eval v+1≤(widthT L).eval v ∧ 2*L.eval v+1≤(widthT L).eval v ∧
      L.eval v*orderBudget (L.eval v)+1≤(widthT L).eval v ∧ primeLimit (L.eval v)≤(widthT L).eval v:=by
  rw [width_value]
  omega

theorem parameter_fit (L:Term h) (v:Fin h→ℕ) (r:ℕ) (bound:r≤primeLimit (L.eval v)):
    r<2^(widthT L).eval v:=
  (bound.trans (width_bounds L v).2.2.2.2.2).trans_lt Nat.lt_two_pow_self

theorem number_fit (L:Term h) (v:Fin h→ℕ) (N:ℕ) (size:N<2^L.eval v):N<2^(widthT L).eval v:=
  size.trans_le (Nat.pow_le_pow_right (by decide) (width_bounds L v).2.1)

theorem powers_fit (L:Term h) (v:Fin h→ℕ) (N k:ℕ) (size:N<2^L.eval v) (degree:k≤orderBudget (L.eval v)):
    N^k<2^(widthT L).eval v:=by
  calc
    N^k≤(2^L.eval v)^k:=Nat.pow_le_pow_left size.le k
    _=2^(L.eval v*k):=(pow_mul ..).symm
    _≤2^(L.eval v*orderBudget (L.eval v)):=Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ degree)
    _<2^(L.eval v*orderBudget (L.eval v)+1):=Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    _≤2^(widthT L).eval v:=Nat.pow_le_pow_right (by decide) (width_bounds L v).2.2.2.2.1

theorem products_fit (L:Term h) (v:Fin h→ℕ) (N:ℕ) (size:N<2^L.eval v):
    ∀a<N,∀b<N,∀c<N,a*b+c<2^(widthT L).eval v:=by
  intro a ab b bb c cb
  exact (NativeModularAffine.arithmetic_bound N (L.eval v) a b c size ab bb cb).trans_le
    (Nat.pow_le_pow_right (by decide) (width_bounds L v).2.2.2.1)

end Paper7.NativeAKSMachine
#print axioms Paper7.NativeAKSMachine.powers_fit
#print axioms Paper7.NativeAKSMachine.products_fit
