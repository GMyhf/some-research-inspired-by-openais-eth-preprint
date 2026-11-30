import NativeEscape
import Paper7.FinitePrecisionChooseCircuit
import Paper7.FinitePrecisionEffective

/-! A fixed four-gate cubic, its full-width parity iterate, and exact halving
of the resulting even remainder. All tests in the proofs are external to
the straight-line circuit. -/

namespace Paper7.FinitePrecision.ParityCircuit

open Paper7.TreeDescent Paper7.HomogeneousCompilation Paper7.ProductContraction

def cubic : Expr ℤ Unit :=
  let x := Expr.atom (.inl ())
  .binary .mul (.binary .mul x x)
    (.binary .add (.atom (.inr 3)) (.binary .mul (.atom (.inr (-2))) x))

def iter : ℕ → Circuit ℤ Unit Unit
  | 0 => .wiring (fun _ => .inl ())
  | m+1 => .seq (iter m) cubic.compile

theorem iter_cost (m:ℕ) : (iter m).gates=4*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iter,Circuit.gates,ih,Expr.compile_ops]
    change 4*m+4=4*(m+1)
    omega

theorem iter_eval {S:Type} [CommRing S] (m:ℕ) (x:S) :
    (iter m).evalMap (Int.castRingHom S) (fun _=>x) ()=NativeEscape.sharpenIter m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iter,Circuit.evalMap,expr_compile,cubic,Expr.evalMap,Wire.evalMap,
      Sum.elim_inl,Sum.elim_inr,Op.eval,ih,NativeEscape.sharpenIter,NativeEscape.sharpen]
    simp only [Int.coe_castRingHom,Int.cast_ofNat,Int.cast_neg]
    ring

noncomputable def parity (w:ℕ) (x:Word w) : Word w :=
  (iter (Nat.clog 2 w)).evalMap (Int.castRingHom (Word w)) (fun _=>x) ()

theorem parity_nat (w n:ℕ) : parity w (n:Word w)=((n%2:ℕ):Word w) := by
  let b:Word w:=(n%2:ℕ)
  have hb : b=0 ∨ b=1 := by
    have hm:=Nat.mod_lt n (by decide:0<2)
    rcases (show n%2=0 ∨ n%2=1 by omega) with h|h <;> simp [b,h]
  have hnat := Nat.mod_add_div n 2
  have hdiff : (n:Word w)-b=2*((n/2:ℕ):Word w) := by
    have h:=congrArg (fun t:ℕ=>(t:Word w)) hnat
    push_cast at h
    dsimp [b]
    linear_combination -h
  let e:=2^(Nat.clog 2 w)
  have hz : (2:Word w)^w=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^w))
  have he : (2:Word w)^e=0 := by
    exact zero_dvd_iff.mp (hz ▸ (pow_dvd_pow (2:Word w) (Nat.le_pow_clog (by decide:1<2) w)))
  have herr:=NativeEscape.iter_error (Nat.clog 2 w) (n:Word w) b hb
  rw [hdiff,mul_pow,show (2:Word w)^(2^Nat.clog 2 w)=0 from he,zero_mul,zero_dvd_iff,sub_eq_zero] at herr
  simpa only [parity,iter_eval,b] using herr

noncomputable def remainder (w:ℕ) (x:Word w) := x-parity w x

theorem remainder_nat (w n:ℕ) : remainder w (n:Word w)=((2*(n/2):ℕ):Word w) := by
  rw [remainder,parity_nat]
  have h:=congrArg (fun t:ℕ=>(t:Word w)) (Nat.mod_add_div n 2)
  push_cast at h ⊢
  linear_combination -h

noncomputable def next (w:ℕ) (x:Word (1+w)) : Word w :=
  publicShift w 1 (remainder (1+w) x)

theorem next_correct (w n:ℕ) :
    2 ∣ (remainder (1+w) (n:Word (1+w))).val ∧ next w (n:Word (1+w))=(n/2:ℕ) := by
  rw [next,remainder_nat]
  have h (t:ℕ) : 2∣((2*t:ℕ):Word (1+w)).val ∧ publicShift w 1 ((2*t:ℕ):Word (1+w))=(t:Word w) := by
    simpa [normalizeWord,narrow] using normalize_multiple 1 1 w le_rfl (t:ℤ)
  exact h (n/2)

#print axioms iter_cost
#print axioms parity_nat
#print axioms next_correct

end Paper7.FinitePrecision.ParityCircuit
